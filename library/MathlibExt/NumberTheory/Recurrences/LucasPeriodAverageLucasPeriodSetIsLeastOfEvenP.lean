/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverage
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicSums
import MathlibExt.NumberTheory.Recurrences.LucasPeriodPowersOfTwo
import MathlibExt.NumberTheory.Recurrences.LucasPeriodAverageTwoAdicPeriodFour

/-!
# Least Lucas period-set multiples for even parameters

For a nondegenerate pair with `P - Q - 1 ≠ 0`, even `P`, and `Q ≡ 1` modulo four, let
`k ≥ 1` and let `n₁ > 1` be odd. Assume `P ≡ -2` and `Q ≡ 1` modulo each prime dividing `n₁`.
The theorem `lucasPeriodSet_isLeast_of_even_p` identifies `2 ^ k * n₁` as the least period-set
multiple. It excludes average-set multiples when `P ≡ 2` modulo four; when `P ≡ 0`, their least
member is twice this number for `k = 1` and this number for `k ≥ 2`, with integral averages for
all recurrences at the stated least member.
The proof combines returns at odd prime powers with the power-of-two period and sum results.

## References

* Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
  Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.20.
-/

namespace MetaMathlibExt

open Matrix

private def periodTransition (params : LucasSequenceParams) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, 1; -params.q, params.p]

private theorem periodTransition_prime_power (params : LucasSequenceParams) (ℓ e : ℕ)
    (hℓ : ℓ.Prime) (hne : ℓ ≠ 2)
    (hP : params.p ≡ -2 [ZMOD ℓ]) (hQ : -params.q ≡ -1 [ZMOD ℓ]) :
    (ℓ ^ (e + 1) : Matrix (Fin 2) (Fin 2) ℤ) ∣
      periodTransition params ^ (2 * ℓ ^ (e + 1)) - 1 := by
  let T := periodTransition params
  let red : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod ℓ) :=
    (Int.castRingHom (ZMod ℓ)).mapMatrix
  let C := red T
  have hcoeff : C = !![0, 1; -1, -2] := by
    have hP' := (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr hP
    have hQ' := (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr hQ
    ext i j
    fin_cases i <;> fin_cases j <;> simp_all [C, red, T, periodTransition]
  have hnil : (C + 1) ^ 2 = 0 := by
    rw [hcoeff, pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  have hnilℓ : (C + 1) ^ ℓ = 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hℓ.two_le
    calc
      (C + 1) ^ ℓ = (C + 1) ^ (2 + j) := congrArg (fun t : ℕ => (C + 1) ^ t) hj
      _ = 0 := by rw [pow_add, hnil, zero_mul]
  have hreturn : C ^ (2 * ℓ) = 1 := by
    have hz : (ℓ : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) = 0 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.natCast_apply, hij]
    obtain ⟨D, hD⟩ := (Commute.neg_one_left (C + 1)).exists_add_pow_prime_eq hℓ
    have hodd := hℓ.odd_of_ne_two hne
    have hc : -1 + (C + 1) = C := by abel
    have hC : C ^ ℓ = -1 := by
      simpa only [hc, hodd.neg_one_pow, hnilℓ, hz, zero_mul, add_zero] using hD
    rw [Nat.mul_comm, pow_mul, hC]
    simp
  have hbase : (ℓ : Matrix (Fin 2) (Fin 2) ℤ) ∣ T ^ (2 * ℓ) - 1 := by
    have hd (i j : Fin 2) : (ℓ : ℤ) ∣ (T ^ (2 * ℓ) - 1) i j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mp
      have hr : red (T ^ (2 * ℓ) - 1) = 0 := by
        rw [map_sub, map_pow, hreturn, map_one, sub_self]
      exact congrArg (fun A : Matrix (Fin 2) (Fin 2) (ZMod ℓ) => A i j) hr
    refine ⟨Matrix.of fun i j => (T ^ (2 * ℓ) - 1) i j / ℓ, ?_⟩
    rw [← nsmul_eq_mul]
    ext i j
    rw [Matrix.smul_apply, Matrix.of_apply, nsmul_eq_mul, Int.mul_ediv_cancel' (hd i j)]
  induction e with
  | zero => simpa using hbase
  | succ e ih =>
    obtain ⟨B, hB⟩ := ih
    have hT : T ^ (2 * ℓ ^ (e + 1)) = 1 + (ℓ ^ (e + 1)) * B := by
      rw [← hB]
      abel
    obtain ⟨D, hD⟩ :=
      (Commute.one_right ((ℓ ^ (e + 1) : Matrix (Fin 2) (Fin 2) ℤ) * B)).exists_add_pow_prime_eq hℓ
    have hpow : (ℓ ^ (e + 2) : Matrix (Fin 2) (Fin 2) ℤ) ∣
        ((ℓ ^ (e + 1) : Matrix (Fin 2) (Fin 2) ℤ) * B) ^ ℓ := by
      have hc : Commute (ℓ ^ (e + 1) : Matrix (Fin 2) (Fin 2) ℤ) B := by
        change (ℓ ^ (e + 1) : Matrix (Fin 2) (Fin 2) ℤ) * B = B * ℓ ^ (e + 1)
        rw [← Nat.cast_pow]
        exact Nat.cast_comm _ _
      rw [hc.mul_pow]
      have he : e + 2 ≤ (e + 1) * ℓ := by nlinarith [hℓ.two_le]
      have hd : (ℓ ^ (e + 2) : Matrix (Fin 2) (Fin 2) ℤ) ∣
          (ℓ ^ (e + 1) : Matrix (Fin 2) (Fin 2) ℤ) ^ ℓ := by
        rw [← pow_mul]
        exact pow_dvd_pow _ he
      exact hd.mul_right _
    have hcross : (ℓ ^ (e + 2) : Matrix (Fin 2) (Fin 2) ℤ) ∣
        (ℓ : Matrix (Fin 2) (Fin 2) ℤ) * ((ℓ ^ (e + 1)) * B) * 1 * D := by
      rw [mul_one, ← mul_assoc, ← pow_succ']
      exact dvd_mul_right _ _ |>.mul_right D
    change (ℓ ^ (e + 2) : Matrix (Fin 2) (Fin 2) ℤ) ∣ T ^ (2 * ℓ ^ (e + 2)) - 1
    rw [pow_succ ℓ (e + 1), ← Nat.mul_assoc, pow_mul, hT, add_comm 1, hD, one_pow,
      add_sub_assoc]
    convert dvd_add hpow hcross using 1; abel

private theorem odd_part_period (params : LucasSequenceParams) (n₁ : ℕ) (hodd : Odd n₁)
    (hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n₁ → params.p ≡ -2 [ZMOD ℓ] ∧
      -params.q ≡ -1 [ZMOD ℓ]) :
    IsCoprime (n₁ : ℤ) (params.q * (params.p - params.q - 1)) ∧
      lucasUPeriod params n₁ ∣ 2 * n₁ := by
  have hn2 : ¬ 2 ∣ n₁ := by
    rintro ⟨u, hu⟩
    obtain ⟨t, ht⟩ := hodd
    omega
  have hcop : IsCoprime (n₁ : ℤ) (params.q * (params.p - params.q - 1)) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change n₁.Coprime (params.q * (params.p - params.q - 1)).natAbs
    apply Nat.coprime_of_dvd
    intro ℓ hℓ hln hlq
    obtain ⟨hP, hQ⟩ := hcong ℓ hℓ hln
    have hP' : (params.p : ZMod ℓ) = -2 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr hP
    have hQ' : (params.q : ZMod ℓ) = 1 := by
      simpa using (ZMod.intCast_eq_intCast_iff _ _ ℓ).mpr hQ.neg
    have hzero : ((params.q * (params.p - params.q - 1) : ℤ) : ZMod ℓ) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).mpr
        (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hlq))
    have hf : (4 : ZMod ℓ) = 0 := by
      apply neg_eq_zero.mp
      convert hzero using 1
      simp only [Int.cast_mul, Int.cast_sub, Int.cast_one, hP', hQ', one_mul]
      ring
    have hlf : ℓ ∣ 4 := (ZMod.natCast_eq_zero_iff _ _).mp hf
    have hl2 : ℓ = 2 := (Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp
      (hℓ.dvd_of_dvd_pow (by simpa using hlf : ℓ ∣ 2 ^ 2))
    exact hn2 (hl2 ▸ hln)
  let T := periodTransition params
  let red : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod n₁) :=
    (Int.castRingHom (ZMod n₁)).mapMatrix
  have hentries (i j : Fin 2) : (n₁ : ℤ) ∣ (T ^ (2 * n₁) - 1) i j := by
    apply Int.dvd_natAbs.mp
    apply Int.natCast_dvd_natCast.mpr
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro ℓ r hℓ hlr
    cases r with
    | zero => simp
    | succ r =>
      have hln : ℓ ∣ n₁ := (dvd_pow_self ℓ (Nat.succ_ne_zero r)).trans hlr
      have hne : ℓ ≠ 2 := fun h => hn2 (h ▸ hln)
      obtain ⟨hP, hQ⟩ := hcong ℓ hℓ hln
      have hbase := periodTransition_prime_power params ℓ r hℓ hne hP hQ
      obtain ⟨t, ht⟩ := mul_dvd_mul_left 2 hlr
      have hd : (ℓ ^ (r + 1) : Matrix (Fin 2) (Fin 2) ℤ) ∣ T ^ (2 * n₁) - 1 := by
        rw [ht, pow_mul]
        exact hbase.trans (by
          simpa only [one_pow] using
            (Commute.one_right (T ^ (2 * ℓ ^ (r + 1)))).sub_dvd_pow_sub_pow t)
      obtain ⟨B, hB⟩ := hd
      apply Int.natCast_dvd_natCast.mp
      apply Int.dvd_natAbs.mpr
      rw [hB, ← Nat.cast_pow, ← nsmul_eq_mul, Matrix.smul_apply, nsmul_eq_mul]
      exact dvd_mul_right _ _
  have hreturn : (red T) ^ (2 * n₁) = 1 := by
    rw [← map_pow]
    ext i j
    change (↑((T ^ (2 * n₁)) i j) : ZMod n₁) = (1 : Matrix (Fin 2) (Fin 2) (ZMod n₁)) i j
    rw [← map_one red]
    apply ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n₁).mpr ?_).symm
    simpa only [Matrix.sub_apply] using hentries i j
  have horbit (j : ℕ) : (red T) ^ j *ᵥ ![0, 1] =
      ![(lucasU params j : ZMod n₁), (lucasU params (j + 1) : ZMod n₁)] := by
    induction j with
    | zero => simp [lucasU_zero, lucasU_one]
    | succ j ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
      ext i
      fin_cases i <;>
        simp [red, T, periodTransition, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          lucasU_add_two, sub_eq_add_neg, neg_mul, Nat.add_assoc]
      ring
  have hstate := horbit (2 * n₁)
  rw [hreturn, Matrix.one_mulVec] at hstate
  refine ⟨hcop, (lucasUPeriod_dvd_iff params n₁ (2 * n₁)).mpr ⟨?_, ?_⟩⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n₁).mp
    exact (congrFun hstate 0).symm
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ n₁).mp
    simpa using sub_eq_zero.mpr (congrFun hstate 1).symm

@[expose] public section

/-- **Least multiples of $2^k n_1$ in the period set for even $P$.** Let $U$ be the Lucas sequence
$U_0 = 0$, $U_1 = 1$, $U_{j+2} = P U_{j+1} - Q U_j$ with nondegenerate parameters
$P, Q \in \mathbb{Z}$. Let $S$ be the set of positive integers $m$ coprime to $Q$ such that the
period of $U$ modulo $m$ divides $m$, and let $S'$ be the set of $m \in S$ with
$m \mid U_1 + \cdots + U_m$. Call $m$ *integral for all recurrences* if every integer sequence
$w$ with $w_{j+2} = P w_{j+1} - Q w_j$ for all $j \ge 0$ satisfies $m \mid w_1 + \cdots + w_m$.

Suppose $P - Q - 1 \ne 0$, $P$ is even and $Q \equiv 1 \pmod 4$. Let $n = 2^k n_1$ with
$k \ge 1$ and $n_1 > 1$ odd, and suppose $P \equiv -2$ and $Q \equiv 1$ modulo every prime
dividing $n_1$. Then every prime dividing $n_1$ divides $P^2 - 4Q$, and $n$ is the least element
of $S$ divisible by $n$. If $P \equiv 2 \pmod 4$, no element of $S'$ is divisible by $n$. If
$P \equiv 0 \pmod 4$, then for $k = 1$ the least element of $S'$ divisible by $n$ is $2n$, and
$2n$ is integral for all recurrences; for $k \ge 2$ the least element of $S'$ divisible by $n$
is $n$, and $n$ is integral for all recurrences.

Source: Michal Křížek and Lawrence Somer, *Period Lengths Modulo n and Average of Terms of
Second Order Linear Recurrences*, INTEGERS 24 (2024), Article A36, Theorem 2.20
(`integers-2024-A36-thm-2-20`). -/
public theorem lucasPeriodSet_isLeast_of_even_p (params : LucasSequenceParams)
    (hnd : IsNondegenerateLucasPair params.p params.q) (hab : params.p - params.q - 1 ≠
        0) (k n₁ : ℕ)
    (hk : 1 ≤ k) (hn₁ : 1 < n₁) (hodd : Odd n₁) (hp : Even params.p)
    (hq4 : -params.q ≡ -1 [ZMOD 4])
    (hcong : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n₁ → params.p ≡ -2 [ZMOD ℓ] ∧ -params.q ≡ -1 [ZMOD ℓ]) :
    (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n₁ → (ℓ : ℤ) ∣ params.p ^ 2 - 4 * params.q) ∧
    IsLeast {x | 2 ^ k * n₁ ∣ x ∧ x ∈ lucasPeriodSet params} (2 ^ k * n₁) ∧
    (params.p ≡ 2 [ZMOD 4] → ¬ ∃ x, 2 ^ k * n₁ ∣ x ∧ x ∈ lucasAverageSet params) ∧
    (params.p ≡ 0 [ZMOD 4] →
      (k = 1 → IsLeast {x | 2 ^ k * n₁ ∣ x ∧ x ∈ lucasAverageSet params} (2 * (2 ^ k * n₁)) ∧
        lucasAllAveragesIntegral params (2 * (2 ^ k * n₁))) ∧
      (2 ≤ k → IsLeast {x | 2 ^ k * n₁ ∣ x ∧ x ∈ lucasAverageSet params} (2 ^ k * n₁) ∧
        lucasAllAveragesIntegral params (2 ^ k * n₁)))
    := by
  have hpos : 0 < 2 ^ k * n₁ := by positivity
  have heven : Even (2 ^ k * n₁) := by
    exact (even_two.pow_of_ne_zero (by omega : k ≠ 0)).mul_right n₁
  have hqOdd : Odd params.q := by
    have hq : (1 : ℤ) ≡ params.q [ZMOD 4] := by simpa using hq4.symm.neg
    obtain ⟨b, hb⟩ := Int.modEq_iff_dvd.mp hq
    exact ⟨2 * b, by omega⟩
  obtain ⟨hcop₁, hperiod₁⟩ := odd_part_period params n₁ hodd hcong
  have hcop₂ (j : ℕ) : IsCoprime ((2 ^ j : ℕ) : ℤ) params.q := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hqOdd.isCoprime_two.symm.pow_left (m := j)
  have hcop (j : ℕ) : IsCoprime ((2 ^ j * n₁ : ℕ) : ℤ) params.q := by
    rw [Nat.cast_mul]
    exact (hcop₂ j).mul_left hcop₁.of_mul_right_left
  have hcombine {z : ℤ} (j : ℕ) (h₂ : ((2 ^ j : ℕ) : ℤ) ∣ z) (h₁ : (n₁ : ℤ) ∣ z) :
      ((2 ^ j * n₁ : ℕ) : ℤ) ∣ z := by
    exact Int.natCast_dvd.mpr ((hodd.coprime_two_left.pow_left j).mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd.mp h₂) (Int.natCast_dvd.mp h₁))
  have hper (j : ℕ) (hj : 1 ≤ j) : 2 ^ j * n₁ ∈ lucasPeriodSet params := by
    have h₂ := ((lucasU_sum_odd_of_even_p params hnd hp hqOdd).2 j).1.2
    have htwo : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
    have h₁ := hperiod₁.trans (mul_dvd_mul_right htwo n₁)
    have h₂' := h₂.2.2.trans (dvd_mul_right (2 ^ j) n₁)
    obtain ⟨ha, hb⟩ := (lucasUPeriod_dvd_iff params (2 ^ j) (2 ^ j * n₁)).mp h₂'
    obtain ⟨hc, hd⟩ := (lucasUPeriod_dvd_iff params n₁ (2 ^ j * n₁)).mp h₁
    exact ⟨by positivity, hcop j, (lucasUPeriod_dvd_iff params _ _).mpr
      ⟨hcombine j ha hc, hcombine j hb hd⟩⟩
  refine ⟨?_, ⟨⟨dvd_rfl, hper k hk⟩, fun x hx => Nat.le_of_dvd hx.2.1 hx.1⟩, ?_, ?_⟩
  · intro ℓ hℓ hl
    obtain ⟨hP, hQ⟩ := hcong ℓ hℓ hl
    have hQ' : params.q ≡ 1 [ZMOD ℓ] := by simpa using hQ.neg
    simpa using ((hP.pow 2).sub (hQ'.mul_left 4)).symm.dvd
  · intro hP
    exact (lucasU_sum_not_dvd_of_p_two_mod_four params hnd hP hq4).2.1 _ hpos heven
  · intro hP
    have hpow := (lucasAverageSet_two_pow_of_p_zero_mod_four params hnd hP hq4).2.2.2.2
    have havg (j : ℕ) (hj : 2 ≤ j) :
        2 ^ j * n₁ ∈ lucasAverageSet params ∧ lucasAllAveragesIntegral params (2 ^ j * n₁) := by
      have h₂ := (hpow j hj).1.1.2
      have htwo : 2 ∣ 2 ^ j := dvd_pow_self 2 (by omega)
      have hlen : 2 * n₁ ∣ 2 ^ j * n₁ := mul_dvd_mul_right htwo n₁
      have hsum₁ := (secondOrder_sum_dvd_of_period_dvd params hab n₁ (by omega) hcop₁).2
        _ (hperiod₁.trans hlen)
      have hsum₂ := (lcm_mem_lucasAverageSet params (2 ^ j) (2 ^ j) (2 ^ j * n₁)
        h₂ h₂ (dvd_mul_right _ _)).2.2.2.2.2
      have hall : lucasAllAveragesIntegral params (2 ^ j * n₁) := by
        intro w hw
        exact hcombine j (hsum₂ w hw) (hsum₁ w hw)
      exact ⟨⟨hper j (by omega), hall _ (lucasU_add_two params)⟩, hall⟩
    constructor
    · intro hk1
      subst k
      have hmem := havg 2 (by decide)
      have heq : 2 * (2 ^ 1 * n₁) = 2 ^ 2 * n₁ := by ring
      rw [heq]
      refine ⟨⟨⟨by refine ⟨2, ?_⟩; norm_num; ring, hmem.1⟩, ?_⟩, hmem.2⟩
      intro x hx
      have hxpos := hx.2.1.1
      have hx2 : 2 ∣ x := (dvd_mul_right 2 n₁).trans (by simpa using hx.1)
      have hx4 : 4 ∣ x := by
        by_contra hn4
        have hxmod : x % 4 = 2 := by omega
        have hno := ((lucasU_sum_odd_of_even_p params hnd hp hqOdd).1 x hxmod).2
        exact hno hx.2.2
      have hn₁x : n₁ ∣ x := (dvd_mul_left n₁ 2).trans (by simpa using hx.1)
      have hdiv := (hodd.coprime_two_left.pow_left 2).mul_dvd_of_dvd_of_dvd
        (by simpa using hx4) hn₁x
      exact Nat.le_of_dvd hxpos hdiv
    · intro hk2
      obtain ⟨hmem, hall⟩ := havg k hk2
      exact ⟨⟨⟨dvd_rfl, hmem⟩, fun x hx => Nat.le_of_dvd hx.2.1.1 hx.1⟩, hall⟩

end
end MetaMathlibExt
