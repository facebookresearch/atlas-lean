/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.RootsOfUnity.Complex
import MathlibExt.NumberTheory.Cyclotomic.HomogenizedCyclotomicProduct
import MathlibExt.NumberTheory.LargeZsigmondyPrimesPrimeDvdHomogenizedCyclotomicCases
import MathlibExt.NumberTheory.Recurrences.EulerFunctionLinearRecurrence

/-!
# The greatest prime factor of Mersenne numbers

`mersenneGreatestPrimeFactorOverN_holds` proves `mersenneGreatestPrimeFactorOverN`.
The greatest prime factor of `2 ^ n - 1`, divided by `n`, tends to infinity.

Fix a positive integer `K`. If all prime factors are at most `K * n`, then at most `K + 1`
distinct primes divide the cyclotomic factor `Φₙ(2)`. Apart from a possible factor of
multiplicity one, each such prime `p` satisfies `n ∣ p - 1`.

To bound the multiplicities, suppose a high power of `p` divides `2 ^ (p - 1) - 1`.
Choose many pairs `(a, b)` for which `2 ^ a * 3 ^ b` has the same residue modulo `p`.
Binomial interpolation and a counting argument give a polynomial relation on the sums of
these pairs. Translating the relation in two ways contradicts the bound on its degree.
The resulting upper bound on `Φₙ(2)` contradicts `2 ^ φ(n) ≤ Φₙ(2) ^ 2` for large `n`.

Source: T. F. Bloom, Erdős Problems, Problem #977, https://www.erdosproblems.com/977.


## Attribution
Source: T. F. Bloom, Erdős Problems, Problem #977, https://www.erdosproblems.com/977 (status
PROVED). UnsolvedMath record UM-30007106 (`EP-977`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MersenneGreatestPrimeFactorErdosProblem977Wanted

/-- Erdős Problem 977: `P(2^n - 1) / n → ∞` as `n → ∞`, where `P(m)` is the greatest prime factor
of `m` (`Nat.maxPrimeFac`). -/
def mersenneGreatestPrimeFactorOverN : Prop :=
  Filter.Tendsto (fun n : ℕ => (Nat.maxPrimeFac (2 ^ n - 1) : ℝ) / n) Filter.atTop Filter.atTop

open Finset Polynomial Filter MetaMathlibExt

noncomputable section

-- A common denominator keeps the binomial basis integral.
private def interp {d : ℕ} (f : Fin d → ℕ) : ℤ[X] :=
  ∑ i, C (↑(d.factorial / i.val.factorial * f i) : ℤ) * descPochhammer ℤ i.val

private def value {d : ℕ} (f : Fin d → ℕ) (b : ℕ) :=
  ∑ i, f i * b.choose i.val

private lemma eval_interp {d : ℕ} (f : Fin d → ℕ) (b : ℕ) :
    (interp f).eval (b : ℤ) = ↑(d.factorial * value f b) := by
  rw [interp, eval_finsetSum, value, Finset.mul_sum, Nat.cast_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, ← Nat.cast_mul]
  congr 1
  have h := Nat.div_mul_cancel (Nat.factorial_dvd_factorial i.isLt.le)
  linear_combination f i * b.choose i.val * h

private lemma deg_interp {d : ℕ} (hd : 0 < d) (f : Fin d → ℕ) :
    (interp f).natDegree < d := by
  apply lt_of_le_of_lt (b := d - 1) _ (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_mul_le.trans
  rw [natDegree_C, zero_add, descPochhammer_natDegree]
  omega

private lemma interp_inj {d : ℕ} {f g : Fin d → ℕ} (h : interp f = interp g) : f = g := by
  funext i
  suffices ∀ k, ∀ hk : k < d, f ⟨k, hk⟩ = g ⟨k, hk⟩ from this i.val i.isLt
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let j : Fin d := ⟨k, hk⟩
    have he := congrArg (eval (k : ℤ)) h
    rw [eval_interp, eval_interp, Nat.cast_inj] at he
    have hv := Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos d) he
    unfold value at hv
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun i ↦ g i * _) (mem_univ j)] at hv
    have heq : ∑ i ∈ univ.erase j, f i * k.choose i.val =
        ∑ i ∈ univ.erase j, g i * k.choose i.val := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hn : i.val ≠ k := fun e ↦ (mem_erase.mp hi).1 (Fin.ext e)
      rcases hn.lt_or_gt with hl | hl
      · rw [ih i.val hl i.isLt]
      · simp [Nat.choose_eq_zero_of_lt hl]
    rw [heq, Nat.add_right_cancel_iff] at hv
    simpa [j] using hv

private lemma value_le {d H : ℕ} (f : Fin d → Fin H) (b : ℕ) :
    value (fun i ↦ (f i).val) b ≤ H * 2 ^ b := by
  calc
    _ ≤ ∑ i : Fin d, H * b.choose i.val :=
      sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (f i).isLt.le
    _ ≤ _ := by
      rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range b.choose, ← Nat.sum_range_choose]
      apply Nat.mul_le_mul_left
      rcases le_total d (b + 1) with h | h
      · exact sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; omega)
      · exact le_of_eq (sum_subset (range_mono h) (f := b.choose) (by
          intro i _ hi
          exact Nat.choose_eq_zero_of_lt (not_lt.mp (mt mem_range.mpr hi)))).symm

private lemma truncated {p m v : ℕ} (hv : v ≡ 1 [MOD p]) (hv' : 1 ≤ v) (b : ℕ) :
    value (fun i : Fin m ↦ (v - 1) ^ i.val) b ≡ v ^ b [MOD p ^ m] := by
  have hd := (Nat.modEq_iff_dvd' hv').mp hv.symm
  have ht : ∑ i ∈ range (b + 1), (v - 1) ^ i * b.choose i = v ^ b := by
    simpa [Nat.sub_add_cancel hv'] using (add_pow (v - 1) 1 b).symm
  rw [← ht, value, Fin.sum_univ_eq_sum_range (fun i ↦ (v - 1) ^ i * b.choose i),
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_sum, Nat.cast_sum]
  rcases le_total m (b + 1) with h | h
  · refine sum_subset (range_mono h) fun i _ hi ↦ ?_
    apply (ZMod.natCast_eq_zero_iff _ _).mpr
    exact dvd_mul_of_dvd_left ((pow_dvd_pow p (not_lt.mp (mt mem_range.mpr hi))).trans
      (pow_dvd_pow_of_dvd hd i)) _
  · symm
    refine sum_subset (range_mono h) fun i _ hi ↦ ?_
    simp [Nat.choose_eq_zero_of_lt (show b < i from not_lt.mp (mt mem_range.mpr hi))]

-- Encode a pair (P, Q) by the coefficients of W * P + c * Q modulo p ^ m,
-- clearing factorial denominators. Here W interpolates the truncated expansion of v ^ b.
private lemma collision {p m d H : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : 0 < d)
    (hmd : m < p ∧ d < p) (hcard : (p ^ m) ^ (m + d) < H ^ d * H ^ d) (v c : ℕ) :
    ∃ f g f' g' : Fin d → Fin H, (f, g) ≠ (f', g') ∧
      ∀ b : ℕ, let w := value (fun i : Fin m ↦ (v - 1) ^ i.val) b
               w * value (fun i ↦ (f i).val) b + c * value (fun i ↦ (g i).val) b ≡
                 w * value (fun i ↦ (f' i).val) b + c * value (fun i ↦ (g' i).val) b
                   [MOD p ^ m] := by
  let W := interp (fun i : Fin m ↦ (v - 1) ^ i.val)
  let B := fun f : Fin d → Fin H ↦ interp (fun i ↦ (f i).val)
  let F := fun z : (Fin d → Fin H) × (Fin d → Fin H) ↦
    W * B z.1 + C (↑(m.factorial * c) : ℤ) * B z.2
  have hdeg : ∀ z, (F z).natDegree < m + d := by
    intro z
    refine lt_of_le_of_lt (natDegree_add_le ..) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt natDegree_mul_le
        (Nat.add_lt_add (deg_interp hm _) (deg_interp hd _))
    · exact lt_of_le_of_lt (natDegree_C_mul_le ..) ((deg_interp hd _).trans_le (by omega))
  let instLocalAuto1 : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let code := fun z (i : Fin (m + d)) ↦ ((F z).coeff i.val : ZMod (p ^ m))
  obtain ⟨⟨f, g⟩, ⟨f', g'⟩, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by
    simpa only [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_fin] using hcard)
  refine ⟨f, g, f', g', hne, fun b ↦ ?_⟩
  have heq : (F (f, g)).map (Int.castRingHom (ZMod (p ^ m))) =
      (F (f', g')).map (Int.castRingHom (ZMod (p ^ m))) := by
    ext i
    rw [coeff_map, coeff_map]
    by_cases hi : i < m + d
    · exact congrFun he ⟨i, hi⟩
    · rw [coeff_eq_zero_of_natDegree_lt ((hdeg _).trans_le (le_of_not_gt hi)),
        coeff_eq_zero_of_natDegree_lt ((hdeg _).trans_le (le_of_not_gt hi))]
  have hev := congrArg (eval (↑(b : ℤ) : ZMod (p ^ m))) heq
  rw [eval_intCast_map, eval_intCast_map] at hev
  simp only [Int.coe_castRingHom, F, W, B, eval_add, eval_mul, eval_C, eval_interp,
    Int.cast_add, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at hev
  apply Nat.ModEq.cancel_left_of_coprime
    (c := m.factorial * d.factorial) (by
      apply Nat.Coprime.pow_left
      apply hp.coprime_iff_not_dvd.mpr
      intro h
      exact (hp.dvd_mul.mp h).elim
        (fun h ↦ hmd.1.not_ge (hp.dvd_factorial.mp h))
        (fun h ↦ hmd.2.not_ge (hp.dvd_factorial.mp h)))
  rw [← ZMod.natCast_eq_natCast_iff]
  simp only [Nat.cast_mul, Nat.cast_add]
  linear_combination hev

private lemma lift_class {p x y : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (hx : p.Coprime x) (h : x ≡ y [MOD p]) (m : ℕ) :
    x ^ p ^ m ≡ y ^ p ^ m [MOD p ^ m] := by
  symm
  rw [Nat.modEq_iff_dvd, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
    pow_dvd_iff_le_emultiplicity, emultiplicity_pow_prime_pow_sub_pow_prime_pow
      (Nat.prime_iff_prime_int.mp hp) (hp.odd_of_ne_two (by omega))
      (Nat.modEq_iff_dvd.mp h.symm) (by
        rw [Int.natCast_dvd_natCast]
        exact hp.coprime_iff_not_dvd.mp hx)]
  exact le_add_self

private def weight (z : ℕ × ℕ) : ℕ := 2 ^ z.1 * 3 ^ z.2

-- Raising the weight to p ^ m fixes the power of 2 modulo p ^ m.
-- The remaining multiplier is v ^ b with v congruent to 1 modulo p.
private lemma twist {p m : ℕ} (hp : p.Prime) (h3 : 3 < p)
    (ht : 2 ^ (p - 1) ≡ 1 [MOD p ^ m]) (z : ℕ × ℕ) (y : ℕ)
    (h : weight z ≡ y [MOD p]) :
    weight z * (3 ^ (p ^ m - 1)) ^ z.2 ≡ y ^ p ^ m [MOD p ^ m] := by
  have h2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (by decide) (by omega))
  have hc : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt (by decide) h3)
  have hm : 0 < p ^ m := pow_pos hp.pos _
  apply Nat.ModEq.trans _ (lift_class hp h3
    ((h2.pow_right z.1).mul_right (hc.pow_right z.2)) h m)
  obtain ⟨k, hk⟩ : p - 1 ∣ p ^ m - 1 := by simpa using Nat.sub_dvd_pow_sub_pow p 1 m
  have he : 2 ^ p ^ m ≡ 2 [MOD p ^ m] := by
    have he' := (ht.pow k).mul_right 2
    rw [← pow_mul, ← hk, ← pow_succ, Nat.sub_add_cancel hm, one_pow, one_mul] at he'
    exact he'
  unfold weight
  rw [mul_pow, pow_right_comm 2, pow_right_comm 3 z.2, mul_assoc, ← mul_pow,
    ← pow_succ', Nat.sub_add_cancel hm]
  exact (he.pow _).symm.mul_right _

private lemma weight_inj : Function.Injective weight := by
  intro x y h
  have hf := congrArg (fun n : ℕ ↦ n.factorization 2) h
  have h3 : (3 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  unfold weight at hf
  rw [Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity : (2 : ℕ) ^ y.1 ≠ 0) (by positivity)] at hf
  have hxy : x.1 = y.1 := by
    simpa [Nat.factorization_pow, Nat.prime_two.factorization_self, h3] using hf
  unfold weight at h
  rw [hxy] at h
  exact Prod.ext hxy (Nat.pow_right_injective (by decide : 2 ≤ 3)
    (Nat.eq_of_mul_eq_mul_left (by positivity) h))

private lemma weight_add (x y : ℕ × ℕ) : weight (x + y) = weight x * weight y := by
  simp only [weight, Prod.fst_add, Prod.snd_add, pow_add]
  ring

-- Translating in two different ways gives a polynomial with too many roots.
private lemma rigid (S : Finset (ℕ × ℕ)) (P Q : ℤ[X])
    (hsize : P.natDegree + Q.natDegree < S.card) (hS : 1 < S.card)
    (hi : Set.InjOn Prod.snd (↑S : Set (ℕ × ℕ)))
    (he : ∀ x ∈ S, ∀ z ∈ S, P.eval (↑(x.2 + z.2) : ℤ) +
      (weight x : ℤ) * weight z * Q.eval (↑(x.2 + z.2) : ℤ) = 0) :
    P = 0 ∧ Q = 0 := by
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hS
  have hroot (R : ℤ[X]) (hr : R.natDegree ≤ P.natDegree + Q.natDegree)
      (hz : ∀ z ∈ S, R.eval (z.2 : ℤ) = 0) : R = 0 := by
    refine R.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (f := fun z : S ↦ (z.val.2 : ℤ)) ?_ (fun z ↦ hz z.val z.property) ?_
    · intro x y hxy
      exact Subtype.ext (hi x.property y.property (Int.ofNat_injective hxy))
    · simpa using hr.trans_lt hsize
  let T := fun (x : ℕ × ℕ) (R : ℤ[X]) ↦ taylor (x.2 : ℤ) R
  have hT (x z : ℕ × ℕ) (R : ℤ[X]) :
      (T x R).eval (z.2 : ℤ) = R.eval (↑(x.2 + z.2) : ℤ) := by
    rw [Nat.cast_add, add_comm, ← taylor_eval]
  have hw (x : ℕ × ℕ) : weight x ≠ 0 := by unfold weight; positivity
  have ha (x y : ℕ × ℕ) :
      (C (weight x : ℤ) * (T x Q * T y P)).natDegree ≤ P.natDegree + Q.natDegree := by
    refine (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans ?_)
    simp [T, add_comm]
  have hid : C (weight u : ℤ) * (T u Q * T v P) =
      C (weight v : ℤ) * (T v Q * T u P) := by
    apply sub_eq_zero.mp
    refine hroot _ ((natDegree_sub_le ..).trans (max_le (ha u v) (ha v u))) ?_
    intro z hz
    simp only [eval_sub, eval_mul, eval_C, hT]
    linear_combination (weight u : ℤ) * Q.eval (↑(u.2 + z.2) : ℤ) * he v hv z hz -
      (weight v : ℤ) * Q.eval (↑(v.2 + z.2) : ℤ) * he u hu z hz
  have hl := congrArg leadingCoeff hid
  simp only [leadingCoeff_mul, leadingCoeff_C, T, leadingCoeff_taylor] at hl
  have hzero : Q.leadingCoeff * P.leadingCoeff = 0 := by
    by_contra hn
    exact huv (weight_inj (Int.ofNat_injective (mul_right_cancel₀ hn hl)))
  rcases mul_eq_zero.mp hzero with hq | hp
  · have hq' := leadingCoeff_eq_zero.mp hq
    exact ⟨by
      have ht := hroot (T u P) (by simp [T]) (by
        intro z hz
        rw [hT]
        simpa [hq'] using he u hu z hz)
      simpa [T] using congrArg leadingCoeff ht, hq'⟩
  · have hp' := leadingCoeff_eq_zero.mp hp
    have ht := hroot (T u Q) (by simp [T]) (by
      intro z hz
      rw [hT]
      simpa [hp', hw] using he u hu z hz)
    exact ⟨hp', by simpa [T] using congrArg leadingCoeff ht⟩

private lemma small_values {d H L : ℕ} (f g : Fin d → Fin H)
    (z : ℕ × ℕ) (hz : z.1 ≤ L ∧ z.2 ≤ L) :
    value (fun i ↦ (f i).val) z.2 + weight z * value (fun i ↦ (g i).val) z.2 ≤
      H * (2 * 12 ^ L) := by
  have hw : weight z ≤ 6 ^ L := by
    rw [show 6 = 2 * 3 by decide, mul_pow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hz.1)
      (Nat.pow_le_pow_right (by decide) hz.2)
  have hb (a : Fin d → Fin H) : value (fun i ↦ (a i).val) z.2 ≤ H * 2 ^ L :=
    (value_le a _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hz.2))
  calc
    _ ≤ 6 ^ L * (H * 2 ^ L) + 6 ^ L * (H * 2 ^ L) :=
      Nat.add_le_add ((hb f).trans (Nat.le_mul_of_pos_left _ (by positivity)))
        (Nat.mul_le_mul hw (hb g))
    _ = _ := by rw [show 12 = 6 * 2 by decide, mul_pow]; ring

private lemma aux_relation {p m d H L : ℕ} (hp : p.Prime) (hm : 0 < m) (hd : 0 < d)
    (hmd : m < p ∧ d < p) (hcard : (p ^ m) ^ (m + d) < H ^ d * H ^ d)
    (hsmall : H * (2 * 12 ^ L) < p ^ m) (v c : ℕ) (hv : v ≡ 1 [MOD p]) (hv' : 1 ≤ v) :
    ∃ P Q : ℤ[X], ¬ (P = 0 ∧ Q = 0) ∧ P.natDegree < d ∧ Q.natDegree < d ∧
      ∀ z : ℕ × ℕ, z.1 ≤ L ∧ z.2 ≤ L → weight z * v ^ z.2 ≡ c [MOD p ^ m] →
        P.eval (z.2 : ℤ) + (weight z : ℤ) * Q.eval (z.2 : ℤ) = 0 := by
  obtain ⟨f, g, f', g', hne, he⟩ := collision hp hm hd hmd hcard v c
  let B := fun a : Fin d → Fin H ↦ interp (fun i ↦ (a i).val)
  have inj : Function.Injective B := by
    intro a a' ha
    exact funext fun i ↦ Fin.ext (congrFun (interp_inj ha) i)
  have deg (a a' : Fin d → Fin H) : (B a - B a').natDegree < d :=
    lt_of_le_of_lt (natDegree_sub_le ..) (max_lt (deg_interp hd _) (deg_interp hd _))
  refine ⟨B f - B f', B g - B g', fun h ↦ hne (Prod.ext (inj (sub_eq_zero.mp h.1))
    (inj (sub_eq_zero.mp h.2))), deg _ _, deg _ _, fun z hz hc ↦ ?_⟩
  have hcop : p.Coprime v := hp.coprime_iff_not_dvd.mpr fun h ↦
    hp.not_dvd_one ((Nat.modEq_zero_iff_dvd.mp (hv.symm.trans (Nat.modEq_zero_iff_dvd.mpr h))))
  let U := fun a : Fin d → Fin H ↦ value (fun i ↦ (a i).val) z.2
  have conv (a b : Fin d → Fin H) :
      value (fun i : Fin m ↦ (v - 1) ^ i.val) z.2 * U a + c * U b ≡
        v ^ z.2 * (U a + weight z * U b) [MOD p ^ m] := by
    rw [mul_add, ← mul_assoc, mul_comm (v ^ z.2) (weight z)]
    exact ((truncated hv hv' _).mul_right _).add (hc.symm.mul_right _)
  have heq := Nat.ModEq.cancel_left_of_coprime
    ((hcop.pow_left m).pow_right z.2) ((conv f g).symm.trans ((he z.2).trans (conv f' g')))
  have h := heq.eq_of_lt_of_lt ((small_values f g z hz).trans_lt hsmall)
    ((small_values f' g' z hz).trans_lt hsmall)
  have hi := congrArg (Nat.cast : ℕ → ℤ) h
  simp only [B, eval_sub, eval_interp, Nat.cast_mul]
  simp only [U, Nat.cast_add, Nat.cast_mul] at hi
  linear_combination (d.factorial : ℤ) * hi

-- If p ^ (5 * s) divides 2 ^ (p - 1) - 1, the relation holds on S + S,
-- where S is a large fiber of the weight modulo p.
private lemma power_bound {p s L : ℕ} (hp : p.Prime) (h3 : 3 < p) (hs : 0 < s)
    (hsp : 10 * s < p) (hbox : p * (20 * s) < L * L)
    (hsmall : 2 * 12 ^ (2 * L) < p ^ s) :
    ¬ p ^ (5 * s) ∣ 2 ^ (p - 1) - 1 := by
  intro h
  have ht := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr h).symm
  obtain ⟨r, _, hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := range L ×ˢ range L) (t := range p) (f := fun x ↦ weight x % p)
    (fun _ _ ↦ mem_range.mpr (Nat.mod_lt _ hp.pos)) (n := 20 * s) (by simpa using hbox)
  let S := (range L ×ˢ range L).filter fun x ↦ weight x % p = r
  change 20 * s < S.card at hr
  let v := 3 ^ (p ^ (5 * s) - 1)
  have hv : v ≡ 1 [MOD p] := by
    have hc : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) h3)
    obtain ⟨k, hk⟩ : p - 1 ∣ p ^ (5 * s) - 1 := by
      simpa using Nat.sub_dvd_pow_sub_pow p 1 (5 * s)
    unfold v
    rw [hk, pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hp hc.symm).pow k
  have hsize : p ^ (4 * s) * (2 * 12 ^ (2 * L)) < p ^ (5 * s) := by
    convert Nat.mul_lt_mul_of_pos_left hsmall (pow_pos hp.pos (4 * s)) using 1
    rw [← pow_add, show 4 * s + s = 5 * s by omega]
  obtain ⟨P, Q, hne, hP, hQ, he⟩ := aux_relation hp (by omega : 0 < 5 * s)
    (by omega : 0 < 10 * s) ⟨by omega, hsp⟩ (H := p ^ (4 * s)) (by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      apply Nat.pow_lt_pow_right hp.one_lt
      nlinarith) hsize v ((r * r) ^ p ^ (5 * s)) hv
      (by unfold v; exact Nat.one_le_pow _ _ (by decide))
  have bounds (x : ℕ × ℕ) (hx : x ∈ S) : x.1 < L ∧ x.2 < L := by
    simpa using (mem_filter.mp hx).1
  have hc (x : ℕ × ℕ) (hx : x ∈ S) : weight x ≡ r [MOD p] := by
    have e := (mem_filter.mp hx).2
    rw [← e]
    exact (Nat.mod_mod _ _).symm
  apply hne
  refine rigid S P Q (by omega) (by omega) ?_ ?_
  · have small (x : ℕ × ℕ) (hx : x ∈ S) : weight x < p ^ (5 * s) := by
      have hb := bounds x hx
      calc
        _ ≤ 12 ^ (2 * L) := by
          rw [show 12 = 3 * 4 by decide, mul_pow]
          exact Nat.mul_le_mul ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) _).trans
            (Nat.pow_le_pow_right (by decide) (by omega)))
            ((Nat.pow_le_pow_left (by decide : 3 ≤ 4) _).trans
              (Nat.pow_le_pow_right (by decide) (by omega)))
        _ < _ := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
          (hsmall.trans_le (Nat.pow_le_pow_right hp.pos (by omega)))
    intro x hx y hy hxy
    have a := twist hp h3 ht x r (hc x hx)
    have b := twist hp h3 ht y r (hc y hy)
    rw [show x.2 = y.2 from hxy] at a
    have hcop : p.Coprime 3 := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) h3)
    have hmod := Nat.ModEq.cancel_right_of_coprime
      (((hcop.pow_left (5 * s)).pow_right _).pow_right _) (a.trans b.symm)
    exact weight_inj (hmod.eq_of_lt_of_lt (small _ hx) (small _ hy))
  · intro x hx z hz
    have hb := bounds x hx
    have hb' := bounds z hz
    have ha := he (x + z) (by simp only [Prod.fst_add, Prod.snd_add]; omega)
      (twist hp h3 ht _ _ (by rw [weight_add]; exact (hc x hx).mul (hc z hz)))
    simpa only [Prod.snd_add, weight_add, Nat.cast_mul] using ha

private def part (n : ℕ) := (homogenizedCyclotomic n 2 1).natAbs

private lemma part_dvd {n : ℕ} (hn : 0 < n) : part n ∣ 2 ^ n - 1 := by
  have h := prod_divisors_homogenizedCyclotomic hn 2 1
  have hd : homogenizedCyclotomic n 2 1 ∣ (2 : ℤ) ^ n - 1 := by
    rw [one_pow] at h
    rw [← h]
    exact dvd_prod_of_mem (fun i ↦ homogenizedCyclotomic i 2 1)
      (Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩)
  rw [show (2 : ℤ) ^ n - 1 = ↑((2 : ℕ) ^ n - 1) by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rfl] at hd
  simpa only [Int.natAbs_natCast, part] using Int.natAbs_dvd_natAbs.mpr hd

-- On the unit circle, the squared distance to 2 exceeds twice that to 1.
private lemma part_lower {n : ℕ} (hn : 2 ≤ n) : 2 ^ n.totient ≤ (part n) ^ 2 := by
  have h0 : n ≠ 0 := by omega
  have he (a : ℤ) : ((homogenizedCyclotomic n a 1).natAbs : ℝ) =
      ∏ z ∈ primitiveRoots n ℂ, ‖(a : ℂ) - z‖ := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, ← Complex.norm_intCast,
      homogenizedCyclotomic_cast (K := ℂ) n a 1 (by simp),
      cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n h0)]
    simp [eval_prod, norm_prod]
  have hp (z : ℂ) (hz : z ∈ primitiveRoots n ℂ) : IsPrimitiveRoot z n :=
    (mem_primitiveRoots (by omega)).mp hz
  have h1 : 0 < (homogenizedCyclotomic n 1 1).natAbs := by
    suffices 0 < ((homogenizedCyclotomic n 1 1).natAbs : ℝ) by exact_mod_cast this
    rw [he]
    apply prod_pos
    intro z hz
    rw [Int.cast_one, norm_pos_iff, sub_ne_zero]
    intro heq
    have ht := (hp z hz).eq_orderOf
    rw [← heq, orderOf_one] at ht
    omega
  have hle : (2 : ℝ) ^ n.totient * ((homogenizedCyclotomic n 1 1).natAbs : ℝ) ^ 2 ≤
      ((part n : ℕ) : ℝ) ^ 2 := by
    rw [part, he, he, ← Complex.card_primitiveRoots n, ← Finset.prod_const,
      ← Finset.prod_pow, ← Finset.prod_pow, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun z hz ↦ ?_
    have hnorm := (hp z hz).norm'_eq_one h0
    have hh : ‖z‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    simp only [Complex.sq_norm, Complex.normSq_apply, Int.cast_one, Int.cast_ofNat,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.re_ofNat,
      Complex.im_ofNat] at hh ⊢
    nlinarith
  have ht : 2 ^ n.totient * (homogenizedCyclotomic n 1 1).natAbs ^ 2 ≤ part n ^ 2 := by
    exact_mod_cast hle
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans ht

private lemma factor_cases {n p : ℕ} (hn : 3 ≤ n) (hp : p.Prime) (hd : p ∣ part n) :
    (p = n.primeFactors.sup id ∧ (part n).factorization p = 1) ∨ n ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd' := hd.trans (part_dvd (by omega))
  have htwo : ¬ p ∣ 2 := by
    intro he
    have hx := dvd_pow_self 2 (by omega : n ≠ 0)
    apply hp.not_dvd_one
    have ha := Nat.dvd_sub (he.trans hx) hd'
    rwa [Nat.sub_sub_self Nat.one_le_two_pow] at ha
  have hz : (2 : ZMod p) ≠ 0 := by
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp htwo
  have pow_iff (j : ℕ) : (p : ℤ) ∣ (2 : ℤ) ^ j - (1 : ℤ) ^ j ↔
      (2 : ZMod p) ^ j = 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [sub_eq_zero]
  let k := orderOf (2 : ZMod p)
  have hmin (j : ℕ) (hj : 0 < j) (hjk : j < k) :
      ¬ (p : ℤ) ∣ (2 : ℤ) ^ j - (1 : ℤ) ^ j := by
    rw [pow_iff]
    exact fun h ↦ hjk.not_ge (Nat.le_of_dvd hj (orderOf_dvd_of_pow_eq_one h))
  have hdiv : (p : ℤ) ∣ homogenizedCyclotomic n (2 : ℕ) (1 : ℕ) := by
    simpa only [Nat.cast_ofNat, Nat.cast_one] using (Int.natCast_dvd.mpr hd :
      (p : ℤ) ∣ homogenizedCyclotomic n 2 1)
  have hr := prime_dvd_homogenizedCyclotomic_cases (by decide : 0 < 1)
    (by decide : 1 < 2) (by decide) (by omega : 2 ≤ n) hp hdiv
    (show 0 < k from Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hz)
      (by have := hp.one_lt; omega))
    (by simpa using (pow_iff k).mpr (pow_orderOf_eq_one _))
    (by simpa using hmin)
  rcases hr with h | h | h
  · exact (htwo (by rw [h.1])).elim
  · rw [h.2.1]
    exact Or.inr (ZMod.orderOf_dvd_card_sub_one hz)
  · refine Or.inl ⟨le_antisymm (le_sup (f := id) h.1) (Finset.sup_le h.2.1), ?_⟩
    rw [Nat.factorization_def _ hp]
    simpa only [Nat.cast_ofNat, Nat.cast_one, part, padicValInt] using h.2.2.2.2

private lemma part_upper {n K s L : ℕ} (hn : 3 ≤ n) (hK : K ≤ n) (hs : 0 < s)
    (hsn : 10 * s ≤ n) (hbox : K * n * (20 * s) < L * L)
    (hsmall : 2 * 12 ^ (2 * L) < n ^ s)
    (hmax : Nat.maxPrimeFac (2 ^ n - 1) ≤ K * n) :
    2 ^ n.totient ≤ n ^ (20 * s * (K + 1)) := by
  have hn₀ : 0 < n := by omega
  have hmn : 2 ^ n - 1 ≠ 0 := by
    have h := Nat.pow_lt_pow_right (by decide : 1 < 2) hn₀
    rw [pow_zero] at h
    omega
  have hpart : part n ≠ 0 := fun h ↦ hmn (zero_dvd_iff.mp (h ▸ part_dvd hn₀))
  have hb (p : ℕ) (h : p ∈ (part n).primeFactors) :
      p ≤ K * n ∧ (p = n.primeFactors.sup id ∨ n ∣ p - 1) ∧
        (part n).factorization p ≤ 5 * s := by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp h
    have hk := (Nat.le_maxPrimeFac hmn hp (hd.trans (part_dvd hn₀))).trans hmax
    refine ⟨hk, ?_⟩
    rcases factor_cases hn hp hd with h | h
    · exact ⟨Or.inl h.1, by rw [h.2]; omega⟩
    have hnp : n < p := by
      have := Nat.le_of_dvd (by have := hp.one_lt; omega : 0 < p - 1) h
      omega
    refine ⟨Or.inr h, le_of_not_gt fun ht ↦ ?_⟩
    have hpow := power_bound hp (by omega) hs (hsn.trans_lt hnp)
      ((Nat.mul_le_mul_right _ hk).trans_lt hbox)
      (hsmall.trans_le (Nat.pow_le_pow_left hnp.le _))
    apply hpow
    have hm : 2 ^ n - 1 ∣ 2 ^ (p - 1) - 1 := by
      simpa using Nat.pow_sub_pow_dvd_pow_sub_pow 2 1 h
    exact (pow_dvd_pow p ht.le).trans ((Nat.ordProj_dvd _ _).trans ((part_dvd hn₀).trans hm))
  have hc : (part n).primeFactors.card ≤ K + 1 := by
    let S := (range K).image fun j ↦ n * j + 1
    have hsub : (part n).primeFactors ⊆ insert (n.primeFactors.sup id) S := by
      intro p hp
      obtain ⟨hle, h, _⟩ := hb p hp
      rcases h with h | ⟨j, hj⟩
      · rw [h]; exact mem_insert_self ..
      · apply mem_insert_of_mem
        have hp1 := (Nat.prime_of_mem_primeFactors hp).one_lt
        refine mem_image.mpr ⟨j, mem_range.mpr ?_, by omega⟩
        rw [mul_comm K n] at hle
        exact lt_of_mul_lt_mul_left (by omega : n * j < n * K) (Nat.zero_le _)
    exact (card_le_card hsub).trans ((card_insert_le ..).trans
      (Nat.add_le_add_right (card_image_le.trans (card_range K).le) _))
  have hu : part n ≤ ((n ^ 2) ^ (5 * s)) ^ (K + 1) := by
    rw [Nat.prod_primeFactors_pow_factorization hpart]
    apply le_trans (b := ∏ _p ∈ (part n).primeFactors, (n ^ 2) ^ (5 * s))
    · refine Finset.prod_le_prod fun p hp ↦ ?_
      have ha := hb p hp
      exact (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ha.2.2).trans
        (Nat.pow_le_pow_left (ha.1.trans (by rw [sq]; exact Nat.mul_le_mul_right _ hK)) _)
    · rw [prod_const]
      exact Nat.pow_le_pow_right (by positivity) hc
  apply (part_lower (by omega : 2 ≤ n)).trans
  apply (Nat.pow_le_pow_left hu 2).trans
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  exact le_of_eq (by congr 1; ring)

open Real

-- The totient bound gives enough room to choose the side of the box.
private lemma ample (D : ℝ) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, D * n < (n.totient : ℝ) * log n := by
  obtain ⟨C, hC, hc⟩ := totient_div_gg_and_sigma_div_ll_log_log.1
  have ht : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ log (log n) / log n) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
  filter_upwards [eventually_ge_atTop 3, ht.eventually (eventually_gt_atTop 1),
    hlim.eventually (gt_mem_nhds (show 0 < C / D by positivity))] with n hn hl h
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hl' := log_pos hl
  have hl₀ : 0 < log n := by linarith
  have hlt := (div_lt_div_iff₀ hl₀ hD).mp h
  have hφ := (div_le_div_iff₀ hl' hn').mp (hc n hn)
  apply lt_of_mul_lt_mul_right _ hl'.le
  nlinarith only [mul_lt_mul_of_pos_right hlt hn', mul_le_mul_of_nonneg_right hφ hl₀.le]

-- Take L proportional to φ(n) and s just above 30 L / log n. The first two bounds
-- involving L allow interpolation. The last bound rules out the resulting factorization.
private lemma parameters (K : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ L s : ℕ, 0 < s ∧ 10 * s ≤ n ∧
      K * n * (20 * s) < L * L ∧ 2 * 12 ^ (2 * L) < n ^ s ∧
      n ^ (20 * s * (K + 1)) < 2 ^ n.totient := by
  let D : ℝ := 2000 * (K + 1 : ℝ)
  have hD : 0 < D := by unfold D; positivity
  have ht : Tendsto (fun n : ℕ ↦ log (n : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ log (n : ℝ) ^ 2 / n) atTop (nhds 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, ht.eventually (eventually_ge_atTop 310),
    hlim.eventually (gt_mem_nhds zero_lt_one),
    ample (D * (1000 * (K + 1 : ℝ))) (by positivity)] with n hn hl hsq hφ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hl' : 0 < log n := by linarith
  have hsq' : log n ^ 2 < n := (div_lt_one hn').mp hsq
  let L := ⌊(n.totient : ℝ) / D⌋₊
  have hL : (L : ℝ) * D ≤ n.totient := (le_div_iff₀ hD).mp (Nat.floor_le (by positivity))
  have hL' : (n.totient : ℝ) < ((L : ℝ) + 1) * D :=
    (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one _)
  have hbox : 620 * (K + 1 : ℝ) * n < L * log n := by
    have h := hφ.trans (mul_lt_mul_of_pos_right hL' hl')
    rw [mul_assoc D, mul_comm _ D, mul_assoc D] at h
    have hu := lt_of_mul_lt_mul_left h hD.le
    nlinarith [log_le_self hn'.le, Nat.cast_nonneg (α := ℝ) K]
  have hlog : log n ≤ (L : ℝ) := by
    apply le_of_mul_le_mul_right _ hl'
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hn'.le]
  have hL₀ : 0 < (L : ℝ) := hl'.trans_le hlog
  let s := ⌊30 * L / log n⌋₊ + 1
  have hs : 30 * (L : ℝ) < s * log n := by
    rw [← div_lt_iff₀ hl']
    simpa [s] using Nat.lt_floor_add_one (30 * L / log n)
  have hs' : (s : ℝ) * log n ≤ 31 * L := by
    have hh := (le_div_iff₀ hl').mp (Nat.floor_le (by positivity : 0 ≤ 30 * L / log n))
    unfold s
    push_cast
    linarith
  refine ⟨L, s, Nat.succ_pos _, ?_, ?_, ?_, ?_⟩
  · have h₁ : 10 * (s : ℝ) ≤ L := by
      nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) s)]
    have h₂ : (L : ℝ) ≤ n.totient :=
      (le_mul_of_one_le_right hL₀.le (by unfold D; linarith [Nat.cast_nonneg (α := ℝ) K] :
        1 ≤ D)).trans hL
    exact (show 10 * s ≤ n.totient by exact_mod_cast h₁.trans h₂).trans (Nat.totient_le n)
  · suffices (K : ℝ) * n * (20 * s) < (L : ℝ) * L by exact_mod_cast this
    apply lt_of_mul_lt_mul_right _ hl'.le
    nlinarith only [mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ (K : ℝ) * n),
      mul_lt_mul_of_pos_right hbox hL₀, mul_pos hn' hL₀]
  · suffices (2 : ℝ) * 12 ^ (2 * L) < (n : ℝ) ^ s by exact_mod_cast this
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow]
    push_cast
    nlinarith [log_le_self (by norm_num : (0 : ℝ) ≤ 2),
      mul_le_mul_of_nonneg_left (log_le_self (by norm_num : (0 : ℝ) ≤ 12)) hL₀.le]
  · suffices (n : ℝ) ^ (20 * s * (K + 1)) < (2 : ℝ) ^ n.totient by exact_mod_cast this
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_pow]
    push_cast
    have h₂ : 1 / 2 ≤ log 2 := by
      have hh := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)
      rw [log_inv] at hh
      linarith
    unfold D at hL
    nlinarith only [hL, mul_pos hL₀ (by positivity : 0 < (K : ℝ) + 1),
      mul_le_mul_of_nonneg_right hs' (by positivity : 0 ≤ (K : ℝ) + 1),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n.totient)]

/--
Resolved true: Stewart proved that `P(a^n - b^n) > n exp(log n / (104 log log n))` for all integers
`a > b > 0` and all large `n`; with `a = 2` and `b = 1` this gives `P(2^n - 1)/n → ∞`, as
erdosproblems.com/977 records. Source: T. F. Bloom, Erdős Problems, Problem #977,
https://www.erdosproblems.com/977 (status PROVED); resolution: C. L. Stewart, On divisors of Lucas
and Lehmer numbers, Acta Math. 211 (2013), 291-314, arXiv:1008.1274, Section 1, (8) (from Theorem
1): if a and b are integers with a > b > 0 then P(a^n - b^n) > n exp(log n / 104 log log n) for n
sufficiently large in terms of the number of distinct prime factors of ab, which 'answers the
question of Schinzel and proves the conjecture of Erdős'; erdosproblems.com/977: 'This was proved in
the affirmative by Stewart', P(2^n - 1) ≫ n^{1 + 1/(104 log log n)} for all large n,
https://arxiv.org/abs/1008.1274.
-/
public theorem mersenneGreatestPrimeFactorOverN_holds : mersenneGreatestPrimeFactorOverN
    := by
  unfold mersenneGreatestPrimeFactorOverN
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_gt b
  filter_upwards [parameters K, eventually_ge_atTop 3, eventually_ge_atTop K]
    with n h hn hKn
  obtain ⟨L, s, hs, hsn, hbox, hsmall, hlt⟩ := h
  have hm : K * n < Nat.maxPrimeFac (2 ^ n - 1) :=
    lt_of_not_ge fun hmax ↦ hlt.not_ge (part_upper hn hKn hs hsn hbox hsmall hmax)
  refine hK.le.trans ((le_div_iff₀ (by exact_mod_cast (by omega : 0 < n) :
    0 < (n : ℝ))).mpr ?_)
  exact_mod_cast hm.le

end

end MathlibExt.NumberTheory.MersenneGreatestPrimeFactorErdosProblem977Wanted
