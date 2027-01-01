/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib

/-! # Complementary divisor pairs in genus-two coefficients -/

namespace MetaMathlibExt
open Finset
private abbrev σ (k n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (d : ℤ) ^ k

private def raw (n : ℕ) : ℤ :=
  n * (σ 3 n - (n : ℤ) * σ 1 n)

private def pairs (n : ℕ) :=
  n.divisorsAntidiagonal.filter fun v ↦ v.1 < v.2

private abbrev A (t : ℕ × ℕ) : ℤ :=
  (t.1 : ℤ) * t.2

private def term (t : ℕ × ℕ) : ℤ :=
  A t * (t.1 + t.2 : ℤ) * (t.2 - t.1 : ℤ) ^ 2

private def leftTerm (n : ℕ) (t : ℕ × ℕ) : ℤ :=
  (n : ℤ) * ((t.1 : ℤ) ^ 3 - n * t.1)

private theorem exchange (n : ℕ) (f : ℕ × ℕ → ℤ) :
    (∑ t ∈ n.divisorsAntidiagonal, f t.swap) = ∑ t ∈ n.divisorsAntidiagonal, f t := by
  apply sum_bijective (fun t ↦ t.swap) (Equiv.prodComm ℕ ℕ).bijective
  · intro t; exact Nat.swap_mem_divisorsAntidiagonal.symm
  · intro t _; rfl

private theorem split (n : ℕ) : raw n = ∑ t ∈ pairs n, term t := by
  let L := leftTerm n
  let f (t : ℕ × ℕ) := if t.2 < t.1 then L t else 0
  have dl : ∑ t ∈ n.divisorsAntidiagonal, L t = raw n := by
    rw [show (∑ t ∈ n.divisorsAntidiagonal, L t) = ∑ d ∈ n.divisors, L (d, n / d) from
        Nat.sum_divisorsAntidiagonal (fun a b ↦ L (a, b))]
    simp only [L, leftTerm, raw, σ, pow_one, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have swap := exchange n f
  rw [← dl, pairs, sum_filter];
  calc
    _ =
        (∑ t ∈ n.divisorsAntidiagonal, if t.1 < t.2 then L t else 0) +
          ∑ t ∈ n.divisorsAntidiagonal, f t := by
      rw [← Finset.sum_add_distrib]; apply sum_congr rfl; intro t ht
      have v := (Nat.mem_divisorsAntidiagonal.mp ht).1
      rcases lt_trichotomy t.1 t.2 with h | h | h
      · simp [f, h, h.not_gt]
      · simp only [L, f, leftTerm, ← v, h, lt_self_iff_false, ite_false, add_zero,
          Nat.cast_mul];
        ring
      · simp [f, h, h.not_gt]
    _ = _ := by
      rw [← swap, ← Finset.sum_add_distrib]; apply sum_congr rfl; intro t ht
      have v : (n : ℤ) = (t.1 : ℤ) * t.2 := by
        exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp ht).1.symm
      by_cases h : t.1 < t.2 <;> simp [f, h, L, leftTerm, term, A, v]; ring

private theorem divsix (t : ℕ × ℕ) : (6 : ℤ) ∣ term t := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp
  simp only [term, A, Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_add,
    Int.cast_natCast]
  exact (by decide +kernel : ∀ x y : ZMod 6, x * y * (x + y) * (y - x) ^ 2 = 0) _ _

private theorem sumC (n : ℕ) : raw n / 6 = ∑ t ∈ pairs n, term t / 6 := by
  have e : (∑ t ∈ pairs n, term t / 6) * 6 = raw n := by
    rw [sum_mul, split]
    apply sum_congr rfl; intro t _; exact Int.ediv_mul_cancel (divsix t)
  rw [← e, Int.mul_ediv_cancel _ (by decide : (6 : ℤ) ≠ 0)]

private theorem sharp (n : ℕ) (hn : 1 < n) :
    (n : ℤ) * (n + 1) * (n - 1 : ℤ) ^ 2 ≤ raw n ∧
      (raw n = (n : ℤ) * (n + 1) * (n - 1 : ℤ) ^ 2 ↔
        n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2) := by
  have base : (1, n) ∈ pairs n :=
    mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _, by omega⟩, hn⟩
  have value : term (1, n) = (n : ℤ) * (n + 1) * (n - 1 : ℤ) ^ 2 := by
    change (1 : ℤ) * n * (1 + n) * (n - 1) ^ 2 = (n : ℤ) * (n + 1) * (n - 1) ^ 2; ring
  let rest := (pairs n).erase (1, n)
  have plus (v : ℕ × ℕ) (h : v ∈ rest) : 0 < term v := by
    obtain ⟨mem, lt⟩ := mem_filter.mp (mem_erase.mp h).2;
    have eq := (Nat.mem_divisorsAntidiagonal.mp mem).1
    have pos : 0 < v.1 := by
      by_contra! e; have z : v.1 = 0 := by omega
      rw [z, zero_mul] at eq; omega
    unfold term A; have x : (0 : ℤ) < v.1 := by exact_mod_cast pos
    have y : (v.1 : ℤ) < v.2 := by exact_mod_cast lt
    exact
      mul_pos (mul_pos (mul_pos x (x.trans y)) (by linarith)) (sq_pos_of_pos (sub_pos.mpr y))
  have id : raw n = (∑ v ∈ rest, term v) + term (1, n) :=
    (split n).trans (sum_erase_add _ _ base).symm
  have nn := sum_nonneg (fun v hv ↦ (plus v hv).le)
  rw [id, ← value]; refine ⟨by linarith, ?_⟩
  have iff0 : (∑ v ∈ rest, term v) = 0 ↔ rest = ∅ := by
    constructor
    · intro zero; apply eq_empty_iff_forall_notMem.mpr; intro v hv
      exact (plus v hv).ne' ((sum_eq_zero_iff_of_nonneg fun v h ↦ (plus v h).le).mp zero v hv)
    · rintro e; simp [e]
  rw [add_eq_right, iff0]; constructor
  · intro empty; by_cases hp : n.Prime; · exact Or.inl hp
    have p := Nat.minFac_prime (by omega : n ≠ 1); have dv := Nat.minFac_dvd n
    have eq := Nat.mul_div_cancel' dv; have lo := Nat.minFac_le_div (by omega : 0 < n) hp
    right; refine ⟨_, p, ?_⟩;
    have notLT : ¬n.minFac < n / n.minFac := by
      intro lt;
      have mem : (n.minFac, n / n.minFac) ∈ rest :=
        mem_erase.mpr
          ⟨(fun e ↦ p.ne_one (congrArg Prod.fst e)),
            mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨eq, by omega⟩, lt⟩⟩
      rw [empty] at mem; exact notMem_empty _ mem
    nlinarith [le_antisymm lo (le_of_not_gt notLT)]
  · intro hp; apply eq_empty_iff_forall_notMem.mpr; rintro ⟨a, b⟩ mem
    obtain ⟨ne, m⟩ := mem_erase.mp mem; obtain ⟨mm, lt⟩ := mem_filter.mp m;
    have eq : a * b = n := (Nat.mem_divisorsAntidiagonal.mp mm).1
    change a < b at lt; have a2 : a ≠ 1 := by rintro rfl; apply ne; simp_all
    have dv : a ∣ n := ⟨b, eq.symm⟩
    rcases hp with pp | ⟨p, pp, h⟩
    · rcases pp.eq_one_or_self_of_dvd a dv with e | e
      · exact a2 e
      · nlinarith [pp.two_le]
    · rw [h] at dv eq; obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow pp).mp dv;
      interval_cases i <;> simp_all [pow_two]; nlinarith [pp.two_le]

private def e2 (n : ℕ) : ℤ :=
  if n = 0 then 1 else -24 * σ 1 n

private def e4 (n : ℕ) : ℤ :=
  if n = 0 then 1 else 240 * σ 3 n

private def e6 (n : ℕ) : ℤ :=
  if n = 0 then 1 else -504 * σ 5 n

private def conv (f g : ℕ → ℤ) (n : ℕ) :=
  ∑ i ∈ range (n + 1), f i * g (n - i)

private def coeffF (n : ℕ) :=
  10 * conv (conv e2 e2) e2 n - 6 * conv e2 e4 n - 4 * e6 n

private theorem multiply (p q : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (p * q) =
      conv (fun i ↦ PowerSeries.coeff i p) (fun i ↦ PowerSeries.coeff i q) n := by
  rw [PowerSeries.coeff_mul]
  exact
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i p * PowerSeries.coeff j q) n

private theorem coefflink (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.C (10 : ℤ) * (PowerSeries.mk e2) ^ 3 -
            PowerSeries.C (6 : ℤ) * (PowerSeries.mk e2 * PowerSeries.mk e4) -
          PowerSeries.C (4 : ℤ) * PowerSeries.mk e6) =
      coeffF n := by
  simp only [pow_succ, pow_zero, one_mul, map_sub, PowerSeries.coeff_C_mul, multiply,
    PowerSeries.coeff_mk, coeffF]

/-- **A sharp divisor-pair bound for the genus-two cover coefficients**

For $n\ge1$ let $C(n)=n(\sigma_3(n)-n\sigma_1(n))/6$. Pairing $d$ with $e=n/d$ gives
$C(n)=\sum_{de=n,\ d<e} n(d+e)(e-d)^2/6$, with each summand integral. For $n>1$,
$6C(n)\ge n(n+1)(n-1)^2$, with equality precisely at primes and squares of primes.
Through degree 60 these are the coefficients of $(10E_2^3-6E_2E_4-4E_6)/103680$,
where $E_2=1-24\sum\sigma_1(n)q^n$, $E_4=1+240\sum\sigma_3(n)q^n$ and
$E_6=1-504\sum\sigma_5(n)q^n$. In degrees 12, 25, 36, 48 and 60 the coefficients
are $3416,62400,311910,1000928,2474640$ respectively.

Source: Don Zagier, [Elliptic Modular Forms and Their Applications](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-74119-0_1/fulltext.pdf#page=60),
§5.3, p. 60, the genus-two example. The divisor-pair bound and finite series check are
arithmetic consequences, not a proof of the geometric interpretation. -/
public theorem sharp_divisor_pair_bound_for_genus_two_cover_coefficients :
    let σ (k n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ) ^ k
    let C (n : ℕ) : ℤ := (n * (σ 3 n - (n : ℤ) * σ 1 n)) / 6
    let v (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) * p.2 * (p.1 + p.2 : ℤ) * (p.2 - p.1 : ℤ) ^ 2
    let E (k : ℕ) (a : ℤ) := PowerSeries.mk (fun n ↦ if n = 0 then 1 else a * σ k n)
    let F :=
      PowerSeries.C (10 : ℤ) * (E 1 (-24)) ^ 3 -
          PowerSeries.C (6 : ℤ) * (E 1 (-24) * E 3 240) -
        PowerSeries.C (4 : ℤ) * E 5 (-504)
    (∀ t : ℕ × ℕ, (6 : ℤ) ∣ v t) ∧
      (∀ n, C n = (∑ t ∈ n.divisorsAntidiagonal with t.1 < t.2, v t / 6)) ∧
        (∀ n : ℕ,
            1 < n →
              (n : ℤ) * (n + 1) * (n - 1 : ℤ) ^ 2 ≤ 6 * C n ∧
                (6 * C n = (n : ℤ) * (n + 1) * (n - 1 : ℤ) ^ 2 ↔
                  n.Prime ∨ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)) ∧
          (∀ n : ℕ, n ≤ 60 → PowerSeries.coeff n F = 103680 * C n) ∧
            (C 1, C 12, C 25, C 36, C 48, C 60) =
              (0, 3416, 62400, 311910, 1000928, 2474640) := by
  intro sig C v E F; refine ⟨divsix, sumC, ?_, ?_, by decide +kernel⟩
  · intro n hn; have dv : (6 : ℤ) ∣ raw n := by rw [split]; exact dvd_sum fun t _ ↦ divsix t
    have e : 6 * C n = raw n := (mul_comm _ _).trans (Int.ediv_mul_cancel dv)
    rw [e]; exact sharp n hn
  · intro n hn; refine (coefflink n).trans ?_
    exact (by decide +kernel : ∀ i : Fin 61, coeffF i = 103680 * (raw i / 6)) ⟨n, by omega⟩

end MetaMathlibExt
