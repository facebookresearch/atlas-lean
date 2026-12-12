/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
# Exact denominators in the weight-twelve Eisenstein expansion
-/

namespace ModularForm
open Finset ArithmeticFunction UpperHalfPlane EisensteinSeries
private instance weightTwelvePrime691 : Fact (Nat.Prime 691) :=
  ⟨by norm_num⟩

private abbrev k :=
  691

private abbrev F :=
  ZMod 691

private noncomputable abbrev v (n : ℕ) :=
  multiplicity 691 n

private noncomputable abbrev d (p : ℕ) :=
  orderOf (p : F)

private noncomputable abbrev geom (x r : ℕ) :=
  ∑ i ∈ range (r + 1), x ^ i

private lemma geoPos (x r : ℕ) : 0 < geom x r := by
  change 0 < ∑ i ∈ range (r + 1), x ^ i
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, by simp, by simp⟩

private lemma noVal {n : ℕ} (h : ¬691 ∣ n) : v n = 0 :=
  multiplicity_eq_zero_of_not_dvd h

private lemma powSub {x n : ℕ} (hx : 0 < x) : (691 ∣ x ^ n - 1) ↔ (x : F) ^ n = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow _ _ hx), Nat.cast_pow,
    Nat.cast_one, sub_eq_zero]

private lemma dPow {p : ℕ} (hp : (p : F) ≠ 0) : orderOf ((p : F) ^ 11) = d p ∧ 0 < d p := by
  have dvd : d p ∣ 690 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hp)
  have co : Nat.Coprime (d p) 11 := (by decide : Nat.Coprime 690 11).of_dvd_left dvd
  have iff (n : ℕ) : orderOf ((p : F) ^ 11) ∣ n ↔ d p ∣ n := by
    rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← orderOf_dvd_iff_pow_eq_one]
    exact ⟨co.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h _⟩
  exact
    ⟨Nat.dvd_antisymm ((iff _).mpr dvd_rfl) ((iff _).mp dvd_rfl),
      Nat.pos_of_dvd_of_pos dvd (by decide)⟩

private noncomputable abbrev part (p r : ℕ) :=
  if p = 691 then 0
  else
    if p % 691 = 1 then v (r + 1)
    else if d p ∣ r + 1 then v (p ^ (11 * d p) - 1) + v ((r + 1) / d p) else 0

private lemma localVal {p : ℕ} (prime : p.Prime) (r : ℕ) :
    v (geom (p ^ 11) r) = part p r := by
  have mult : geom (p ^ 11) r * (p ^ 11 - 1) = (p ^ 11) ^ (r + 1) - 1 :=
    geom_sum_mul_of_one_le (Nat.one_le_pow _ _ prime.pos) _
  have xgt : 1 < p ^ 11 := one_lt_pow₀ prime.one_lt (by decide)
  have gp := geoPos (p ^ 11) r
  have mv := Nat.multiplicity_mul (p := 691) gp.ne' (Nat.sub_ne_zero_of_lt xgt)
  rw [mult] at mv
  by_cases same : p = 691
  · subst p; rw [part, ite_eq_left rfl]; apply noVal; rw [← ZMod.natCast_eq_zero_iff]
    change ((∑ i ∈ range (r + 1), (691 ^ 11) ^ i : ℕ) : F) ≠ 0
    simp only [Nat.cast_sum, Nat.cast_pow, ZMod.natCast_self,
      zero_pow (by decide : 11 ≠ 0)]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ ne; simp [zero_pow ne]
    · simp
  · have nz : (p : F) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact fun h =>
        same ((Nat.prime_dvd_prime_iff_eq (Fact.out : Nat.Prime 691) prime).mp h).symm
    have nd : ¬691 ∣ p ^ 11 := fun h =>
      nz
        (by
          simpa [ZMod.natCast_eq_zero_iff] using
            (Fact.out : Nat.Prime 691).dvd_of_dvd_pow h)
    obtain ⟨op, dp⟩ := dPow nz
    have ord : ∀ n, 691 ∣ (p ^ 11) ^ n - 1 ↔ d p ∣ n := by
      intro n
      rw [powSub (by positivity), (by norm_cast : ((p ^ 11 : ℕ) : F) = (p : F) ^ 11), ←
        orderOf_dvd_iff_pow_eq_one, op]
    rw [part, ite_eq_right same]; by_cases one : p % 691 = 1
    · rw [ite_eq_left one]
      have eq : (p : F) = 1 := by
        apply ZMod.val_injective
        simpa [ZMod.val_natCast, show (1 : F).val = 1 from rfl] using one
      have hx : 691 ∣ p ^ 11 - 1 := by simp [powSub prime.pos, eq]
      have lte :=
        Nat.multiplicity_pow_sub_pow (p := 691) (by decide) xgt hx nd (n := r + 1)
          (by omega)
      rw [one_pow] at lte; unfold v; omega
    · rw [ite_eq_right one]
      have no : ¬691 ∣ p ^ 11 - 1 := by
        intro h
        have o : d p ∣ 1 := (ord 1).mp (by simpa using h)
        have hp1 : (p : F) = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one o)
        apply one
        simpa [ZMod.val_natCast, show (1 : F).val = 1 from rfl] using
          congrArg ZMod.val hp1
      have vx := noVal no; by_cases yes : d p ∣ r + 1
      · rw [ite_eq_left yes]; let m := (r + 1) / d p
        have eq : d p * m = r + 1 := Nat.mul_div_cancel' yes
        have mm : m ≠ 0 := by intro z; rw [z, mul_zero] at eq; omega
        have xd : 1 < (p ^ 11) ^ (d p) := one_lt_pow₀ xgt dp.ne'
        have valid := (ord (d p)).mpr dvd_rfl
        have xx : ¬691 ∣ (p ^ 11) ^ (d p) := fun h =>
          nd ((Fact.out : Nat.Prime 691).dvd_of_dvd_pow h)
        have lte := Nat.multiplicity_pow_sub_pow (p := 691) (by decide) xd valid xx mm
        rw [one_pow, ← pow_mul, eq] at lte; rw [pow_mul p 11 (d p)]
        dsimp only [v, m] at *; omega
      · rw [ite_eq_right yes]; have z := noVal (fun h => yes ((ord _).mp h))
        dsimp only [v] at *; omega

private lemma prodVal {ι : Type*} (s : Finset ι) (f : ι → ℕ) (pos : ∀ i ∈ s, 0 < f i) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
    induction s using Finset.induction_on with
  | empty => simp [v]
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    change multiplicity 691 (_ * _) = _
    rw [Nat.multiplicity_mul (p := 691) (pos i (mem_insert_self ..)).ne'
        (Finset.prod_pos (fun x hx => pos _ (mem_insert_of_mem hx))).ne',
      ← ih (fun x hx => pos _ (mem_insert_of_mem hx))]

private lemma globalVal (n : ℕ) (hn : 0 < n) :
    v (sigma 11 n) = ∑ p ∈ n.primeFactors, part p (n.factorization p) := by
  have eq := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 11) hn.ne'
  have e : sigma 11 n = ∏ p ∈ n.primeFactors, geom (p ^ 11) (n.factorization p) := by
    simpa only [geom, ← pow_mul, mul_comm 11] using eq
  rw [e, prodVal _ _ (fun p _ => geoPos _ _)]
  exact sum_congr rfl fun p hp => localVal (Nat.prime_of_mem_primeFactors hp) _

private noncomputable abbrev A (n : ℕ) : ℚ :=
  (65520 * (sigma 11 n : ℕ) : ℕ) / (691 : ℚ)

private lemma valuation {n : ℕ} (hn : 0 < n) :
    padicValRat 691 (A n) = (v (sigma 11 n) : ℤ) - 1 := by
  have pos : 0 < sigma 11 n := by
    rw [sigma_apply]
    exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨1, Nat.one_mem_divisors.mpr hn.ne', by simp⟩
  change padicValRat 691 (((65520 * sigma 11 n : ℕ) : ℚ) / ((691 : ℕ) : ℚ)) = _
  rw [padicValRat.div (by positivity) (by norm_num), padicValRat.of_nat,
    padicValRat.of_nat, Nat.multiplicity_mul (by decide : 65520 ≠ 0) pos.ne',
    multiplicity_eq_zero_of_not_dvd (by decide : ¬691 ∣ 65520), zero_add]
  simp [v, Nat.Prime.multiplicity_self (p := 691)]

private lemma denominator {n : ℕ} (hn : 0 < n) :
    (A n).den = if v (sigma 11 n) = 0 then 691 else 1 := by
  let b := 65520 * sigma 11 n; have rep : A n = (b : ℚ) / (691 : ℤ) := rfl
  have dv : (A n).den ∣ 691 := by
    have h := Rat.den_dvd (b : ℤ) 691; rw [← Rat.intCast_div_eq_divInt] at h
    have eq : ((b : ℤ) : ℚ) / (691 : ℤ) = A n := by rw [rep]; norm_cast
    rw [eq] at h; exact Int.natCast_dvd_natCast.mp h
  have one : (A n).den = 1 ↔ 691 ∣ sigma 11 n := by
    rw [rep]
    have h := Rat.den_div_intCast_eq_one_iff (b : ℤ) 691 (by decide)
    rw [show (b : ℚ) = ((b : ℤ) : ℚ) from (by norm_cast), h]
    change (691 : ℤ) ∣ (b : ℤ) ↔ _
    rw [← show ((691 : ℕ) : ℤ) = 691 from rfl, Int.natCast_dvd_natCast]
    exact
      ⟨(by decide : Nat.Coprime 691 65520).dvd_of_dvd_mul_left, fun d =>
        dvd_mul_of_dvd_right d 65520⟩
  have pos : 0 < sigma 11 n := by
    rw [sigma_apply]
    exact
      Finset.sum_pos' (fun _ _ => Nat.zero_le _)
        ⟨1, Nat.one_mem_divisors.mpr hn.ne', by simp⟩
  have z : v (sigma 11 n) = 0 ↔ ¬691 ∣ sigma 11 n :=
    multiplicity_eq_zero (Nat.finiteMultiplicity_iff.mpr ⟨by decide, pos⟩)
  split_ifs with eq
  · exact
      ((Fact.out : Nat.Prime 691).eq_one_or_self_of_dvd _ dv).resolve_left
        (fun h => z.mp eq (one.mp h))
  · exact one.mpr (not_not.mp (fun no => eq (z.mpr no)))

private lemma twoOrder : d 2 = 230 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · decide +kernel
  · intro p hp h; have small := Nat.le_of_dvd (by decide : 0 < 230) h
    exact
      (by decide +kernel :
          ∀ q : Fin 231, q.val.Prime → q.val ∣ 230 → (2 : F) ^ (230 / q.val) ≠ 1)
        ⟨p, by omega⟩ hp h

private lemma twoDen (r : ℕ) : (A (2 ^ r)).den = 1 ↔ 230 ∣ r + 1 := by
  rw [denominator (by positivity), sigma_apply_prime_pow Nat.prime_two]
  have h := localVal Nat.prime_two r
  change v (∑ i ∈ range (r + 1), (2 ^ 11) ^ i) = part 2 r at h
  simp only [← pow_mul, mul_comm 11] at h; rw [h]
  simp only [part, show (2 : ℕ) ≠ 691 by decide, show 2 % 691 ≠ 1 by decide, ite_false,
    twoOrder]
  by_cases div : 230 ∣ r + 1
  · have po : 0 < v (2 ^ (11 * 230) - 1) :=
      multiplicity_pos_of_dvd
        ((powSub (by decide)).mpr
          (orderOf_dvd_iff_pow_eq_one.mp
            (by rw [show orderOf (↑(2 : ℕ) : F) = 230 from twoOrder]; decide)))
        (Nat.finiteMultiplicity_iff.mpr
          ⟨by decide, Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) (by decide))⟩)
    rw [ite_eq_left div,
      ite_eq_right (by omega : v (2 ^ (11 * 230) - 1) + v ((r + 1) / 230) ≠ 0)]
    exact iff_of_true rfl div
  · simp [div]

private lemma bernTwelve : bernoulli 12 = -691 / 2730 := by
  let tab : Fin 13 → ℚ :=
    ![1, -1 / 2, 1 / 6, 0, -1 / 30, 0, 1 / 42, 0, -1 / 30, 0, 5 / 66, 0, -691 / 2730]
  have recurrence :
    ∀ n : Fin 13,
      (∑ i : Fin (n.val + 1), ((n.val + 1).choose i.val : ℚ) * tab ⟨i.val, by omega⟩) =
        (if n.val = 0 then 1 else 0) :=
    by decide +kernel
  have all (n : ℕ) (hn : n < 13) : bernoulli n = tab ⟨n, hn⟩ := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h := sum_bernoulli (n + 1); have q := recurrence ⟨n, hn⟩
      rw [Finset.sum_range_succ] at h; rw [Fin.sum_univ_castSucc] at q
      have eq :
        (∑ i ∈ range n, ((n + 1).choose i : ℚ) * bernoulli i) =
          ∑ i : Fin n, ((n + 1).choose i.val : ℚ) * tab ⟨i.val, by omega⟩ := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact sum_congr rfl fun i _ => by rw [ih i.val i.isLt (by omega)]
      rw [eq] at h
      simp only [Fin.val_castSucc, Fin.val_last, Nat.choose_succ_self_right, Nat.cast_add,
        Nat.cast_one] at q h
      change _ + _ * tab ⟨n, hn⟩ = ite (n = 0) 1 0 at q
      have e : (n + 1 = 1) ↔ n = 0 := by omega
      rw [show (if n + 1 = 1 then (1 : ℚ) else 0) = (if n = 0 then 1 else 0) from
          if_congr e rfl rfl] at h
      apply mul_left_cancel₀ (show (n : ℚ) + 1 ≠ 0 by positivity); linarith
  exact all 12 (by decide)

/-- **Exact denominators of the weight-twelve Eisenstein coefficients.**
For the constant-term-one Eisenstein series of weight twelve, the coefficient at positive
index $n$ is $65520\,\sigma_{11}(n)/691$. Its valuation at 691 is minus one plus the sum
of the following contributions, one for each prime power $p^r$ exactly dividing $n$.
At $p=691$ the contribution is zero. At $p\equiv1\pmod{691}$ it is the valuation of
$r+1$. Otherwise let $d$ be the multiplicative order of $p$ modulo 691. The contribution
is zero unless $d$ divides $r+1$, and then it is the sum of the valuations of
$p^{11d}-1$ and $(r+1)/d$. The reduced denominator is 691 when all contributions are zero,
and one otherwise. Along the powers $2^r$ the first integral coefficient occurs at
$r=229$; the full condition is $230\mid r+1$.

The calculation uses the Bernoulli-normalized Fourier expansion. It does not assume a
congruence for the discriminant eigenform or an assertion about its coefficients.

Source: J. S. Milne, [*Modular Functions and Modular Forms*](https://www.jmilne.org/math/CourseNotes/MF.pdf),
v1.31, §4, Proposition 4.20, pp. 56–57, and the normalized Eisenstein examples before
§5, Lemma 5.25, p. 78. The valuation and exact denominator are deductions. -/
public theorem weight_twelve_eisenstein_denominator_at_every_index :
    let a (n : ℕ) : ℚ := (65520 * (sigma 11 n : ℕ) : ℕ) / (691 : ℚ)
    let weight (p r : ℕ) :=
      let d := orderOf (p : ZMod 691)
      if p = 691 then 0
      else
        if p % 691 = 1 then multiplicity 691 (r + 1)
        else
          if d ∣ r + 1 then
            multiplicity 691 (p ^ (11 * d) - 1) + multiplicity 691 ((r + 1) / d)
          else 0
    (∀ n : ℕ,
        0 < n →
          let total := ∑ p ∈ n.primeFactors, weight p (n.factorization p)
          PowerSeries.coeff n (qExpansion 1 (ModularForm.E (by decide : 3 ≤ 12))) =
              (a n : ℂ) ∧
            padicValRat 691 (a n) = (total : ℤ) - 1 ∧
              (a n).den = if total = 0 then 691 else 1) ∧
      (∀ r : ℕ, (a (2 ^ r)).den = 1 ↔ 230 ∣ r + 1) ∧
        (a (2 ^ 229)).den = 1 ∧ ∀ r < 229, (a (2 ^ r)).den = 691 := by
  intro a weight; refine ⟨?_, twoDen, (twoDen 229).mpr (by decide), ?_⟩
  · intro n hn total
    have eq :=
      EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 12) (by decide : Even 12) n
    rw [ite_eq_right hn.ne', bernTwelve] at eq
    refine
      ⟨?_, (valuation hn).trans (by rw [globalVal n hn]),
        (denominator hn).trans (by rw [globalVal n hn])⟩
    rw [eq]; dsimp [a]; push_cast; norm_num; ring
  · intro r hr
    have ne : (A (2 ^ r)).den ≠ 1 := fun eq =>
      (by omega : ¬230 ∣ r + 1) ((twoDen r).mp eq)
    change (A (2 ^ r)).den = 691; rw [denominator (by positivity)] at ne ⊢
    split_ifs at * <;> simp_all


end ModularForm
