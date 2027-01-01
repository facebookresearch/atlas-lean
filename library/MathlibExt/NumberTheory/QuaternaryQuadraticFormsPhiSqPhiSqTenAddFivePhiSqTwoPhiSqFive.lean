/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.Ramanujan
public import MathlibExt.NumberTheory.ModularForms.JacobiTheta.PhiSqMulPhiSqTenEisenstein
public import MathlibExt.NumberTheory.QuaternaryQuadraticFormsPhiSqTwoMulPhiSqFiveEisenstein
public import MathlibExt.NumberTheory.SumSquares.RepresentationCount

import MathlibExt.NumberTheory.SumSquares.JacobiFourSquares
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanEntry30
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanProductSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.Partition.OddDesignatedSummandsF1MulF3TwoDissection

/-!
# A theta identity for two quaternary forms

We prove `MetaMathlibExt.phi_sq_phi_sq_ten_add_five_phi_sq_two_phi_sq_five`
by combining the level-40 Eisenstein formulas with Jacobi’s four-square formula
and Ramanujan’s theta parity identities.
-/

open scoped ArithmeticFunction.sigma BigOperators

namespace MetaMathlibExt

@[expose] public section

local notation "𝔣" x:max => QPochhammer.qPochhammerInfRaw x x
local notation "φ" x:max => ramanujanThetaRaw x x
local notation "ψ" x:max => ramanujanThetaRaw x (x ^ 3)
local notation "𝐏" x:max =>
  (1 - 24 * tsum fun m : ℕ => ((m + 1 : ℕ) : ℂ) * x ^ (m + 1) / (1 - x ^ (m + 1)))

section Helpers

private lemma square_term (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm q q n = q ^ n.natAbs ^ 2 := by
  rw [ramanujanThetaTerm, ← pow_add]
  congr 1
  have hp : 0 ≤ n * (n + 1) := by
    rcases le_or_gt n (-1) with hn | hn
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hm : 0 ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with hn | hn
    · exact mul_nonneg_of_nonpos_of_nonpos hn (by omega)
    · exact mul_nonneg hn.le (by omega)
  have hp' := Int.ediv_mul_cancel (Int.even_mul_succ_self n).two_dvd
  have hm' := Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
  apply Int.ofNat_inj.mp
  rw [Nat.cast_add, Int.toNat_of_nonneg (Int.ediv_nonneg hp (by decide)),
    Int.toNat_of_nonneg (Int.ediv_nonneg hm (by decide)), Nat.cast_pow,
    Int.natAbs_pow_two]
  linarith only [hp', hm']

private lemma theta_vectors (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (fun x : Fin k → ℤ => ‖q ^ (∑ i, (x i).natAbs ^ 2)‖) ∧
      HasSum (fun x : Fin k → ℤ => q ^ (∑ i, (x i).natAbs ^ 2)) ((φ q) ^ k) := by
  have hs : Summable (fun n : ℤ => ‖q ^ n.natAbs ^ 2‖) := by
    simpa only [square_term] using
      ramanujanTheta_summable q q (by
        simpa only [← sq] using f1_mul_f3_two_dissection.norm_pow_lt_one hq two_ne_zero)
  have ht : HasSum (fun n : ℤ => q ^ n.natAbs ^ 2) (φ q) := by
    simpa only [ramanujanThetaRaw, square_term] using hs.of_norm.hasSum
  induction k with
  | zero =>
    constructor
    · exact (hasSum_fintype
        (fun x : Fin 0 → ℤ => ‖q ^ (∑ i, (x i).natAbs ^ 2)‖)).summable
    · simp
  | succ k ih =>
    have hn : Summable (fun p : ℤ × (Fin k → ℤ) =>
        ‖q ^ p.1.natAbs ^ 2‖ * ‖q ^ (∑ i, (p.2 i).natAbs ^ 2)‖) :=
      summable_mul_of_summable_norm
        (f := fun n : ℤ => ‖q ^ n.natAbs ^ 2‖)
        (g := fun x : Fin k → ℤ => ‖q ^ (∑ i, (x i).natAbs ^ 2)‖)
        (by simpa only [norm_norm] using hs) (by simpa only [norm_norm] using ih.1)
    have hm : Summable (fun p : ℤ × (Fin k → ℤ) =>
        q ^ p.1.natAbs ^ 2 * q ^ (∑ i, (p.2 i).natAbs ^ 2)) :=
      summable_mul_of_summable_norm
        (f := fun n : ℤ => q ^ n.natAbs ^ 2)
        (g := fun x : Fin k → ℤ => q ^ (∑ i, (x i).natAbs ^ 2)) hs ih.1
    constructor
    · apply (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).summable_iff.mp
      simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ,
        pow_add, norm_mul] using hn
    · apply (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).hasSum_iff.mp
      simpa only [Function.comp_def, Fin.consEquiv_apply, Fin.sum_univ_succ,
        Fin.cons_zero, Fin.cons_succ,
        pow_add, pow_succ, mul_comm] using ht.mul ih.2 hm

/-- **The fourth power of Ramanujan's theta function counts sums of four squares.** Let $q$ be
a complex number with $|q| < 1$, write $\varphi(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$ for
Ramanujan's theta function, and for $n \in \mathbb{N}$ let $r_4(n)$ be the number of
$x \in \mathbb{Z}^4$ with $x_1^2 + x_2^2 + x_3^2 + x_4^2 = n$. Then
$$\sum_{n=0}^{\infty} r_4(n)\, q^n = \varphi(q)^4,$$
where the series converges unconditionally. -/
public theorem hasSum_representationNumber_four_mul_pow (q : ℂ) (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (SumSquares.representationNumber 4 n : ℂ) * q ^ n)
      ((φ q) ^ 4) := by
  let g (x : Fin 4 → ℤ) := ∑ i, (x i).natAbs ^ 2
  have hg (n : ℕ) : g ⁻¹' {n} = SumSquares.solutions 4 n := by
    ext x
    change g x = n ↔ dotProduct x x = (n : ℤ)
    rw [← Nat.cast_inj (R := ℤ)]
    simp only [g, Nat.cast_sum, Nat.cast_pow, Int.natAbs_pow_two, dotProduct, ← sq]
  have hf := (theta_vectors q hq 4).2.tsum_fiberwise g
  apply hf.congr_fun
  intro n
  have he : (∑' x : ↑(g ⁻¹' {n}), q ^ g x) = ∑' _x : ↑(g ⁻¹' {n}), q ^ n := by
    apply tsum_congr
    intro x
    rw [show g x = n from x.2]
  rw [he, tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq, hg]
  rfl

private lemma divisors_four (n : ℕ) :
    ∑ d ∈ n.divisors with 4 ∣ d, d = if 4 ∣ n then 4 * σ 1 (n / 4) else 0 := by
  classical
  by_cases hn : 4 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [ite_eq_left (dvd_mul_right 4 m), Nat.mul_div_right m (by decide)]
    have he : (4 * m).divisors.filter (fun d => 4 ∣ d) = m.divisors.image (4 * ·) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_image, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hd, hne⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, by omega⟩, rfl⟩
        exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp hd
      · rintro ⟨k, ⟨hk, hm⟩, rfl⟩
        exact ⟨⟨mul_dvd_mul_left 4 hk, by omega⟩, dvd_mul_right 4 k⟩
    rw [he, Finset.sum_image (by
      intro a _ b _ h
      change 4 * a = 4 * b at h
      omega), ← Finset.mul_sum,
      ArithmeticFunction.sigma_one_apply]
  · rw [ite_eq_right hn]
    apply Finset.sum_eq_zero
    intro d hd
    exact False.elim (hn ((Finset.mem_filter.mp hd).2.trans
      (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1))

private lemma four_coefficient (n : ℕ) (hn : n ≠ 0) :
    (SumSquares.representationNumber 4 n : ℂ) =
      8 * (σ 1 n : ℂ) - 32 * (if 4 ∣ n then (σ 1 (n / 4) : ℂ) else 0) := by
  have h := Finset.sum_filter_add_sum_filter_not n.divisors (fun d => 4 ∣ d) id
  simp only [id_eq] at h
  rw [divisors_four, ← ArithmeticFunction.sigma_one_apply] at h
  have hc := SumSquares.representationNumber_four n (Nat.pos_of_ne_zero hn)
  have h' := congrArg (fun n : ℕ => (n : ℂ)) h
  have hc' := congrArg (fun n : ℕ => (n : ℂ)) hc
  push_cast at h' hc'
  split_ifs at h' ⊢ <;> linear_combination hc' + 8 * h'

private lemma four_zero : SumSquares.representationNumber 4 0 = 1 := by
  have he : SumSquares.solutions 4 0 = {0} := by
    ext x
    simp only [SumSquares.mem_solutions, Nat.cast_zero, Set.mem_singleton_iff]
    constructor
    · intro hx
      funext i
      have hi : x i * x i ≤ dotProduct x x :=
        Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
      rw [hx] at hi
      change x i = 0
      nlinarith [sq_nonneg (x i)]
    · rintro rfl
      simp [dotProduct]
  simp [SumSquares.representationNumber, he]

private lemma sigma_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (σ 1 n : ℂ) * q ^ n) := by
  apply Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 2 hq)
  intro n
  simp only [norm_mul, Complex.norm_natCast, norm_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast ArithmeticFunction.sigma_le_pow_succ 1 n

private lemma restricted_sigma_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (if 4 ∣ n then (σ 1 (n / 4) : ℂ) else 0) * q ^ n) := by
  apply Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 2 hq)
  intro n
  split_ifs with hn
  · simp only [norm_mul, Complex.norm_natCast, norm_pow]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (ArithmeticFunction.sigma_le_pow_succ 1 (n / 4)).trans
      (Nat.pow_le_pow_left (Nat.div_le_self n 4) 2)
  · simp only [zero_mul, norm_zero, norm_mul, norm_pow, Complex.norm_natCast]
    positivity

private lemma restricted_sigma_tsum (q : ℂ) :
    (∑' n : ℕ, (if 4 ∣ n then (σ 1 (n / 4) : ℂ) else 0) * q ^ n) =
      ∑' n : ℕ, (σ 1 n : ℂ) * (q ^ 4) ^ n := by
  have hi : Function.Injective (fun n : ℕ => 4 * n) := by
    intro a b h
    change 4 * a = 4 * b at h
    omega
  have hs : Function.support (fun n : ℕ =>
      (if 4 ∣ n then (σ 1 (n / 4) : ℂ) else 0) * q ^ n) ⊆
        Set.range (fun n : ℕ => 4 * n) := by
    intro n hn
    by_cases hd : 4 ∣ n
    · obtain ⟨k, hk⟩ := hd
      exact ⟨k, hk.symm⟩
    · simp [hd, Function.mem_support] at hn
  rw [← hi.tsum_eq hs]
  apply tsum_congr
  intro n
  simp [pow_mul]

private lemma eisenstein_sigma (q : ℂ) (hq : ‖q‖ < 1) :
    𝐏 q = 1 - 24 * ∑' n : ℕ, (σ 1 n : ℂ) * q ^ n := by
  have h := tsum_pow_div_one_sub_eq_tsum_sigma hq 1
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ =>
    (n : ℂ) ^ 1 * q ^ n / (1 - q ^ n)),
    tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (σ 1 n : ℂ) * q ^ n)] at h
  rw [(sigma_summable q hq).tsum_eq_zero_add]
  simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add]
  simp only [pow_one] at h
  rw [h]

/-- **The fourth power of Ramanujan's theta function in terms of Eisenstein series.** Let $q$
be a complex number with $|q| < 1$. Write $\varphi(q) = \sum_{n \in \mathbb{Z}} q^{n^2}$ for
Ramanujan's theta function and
$$P(x) = 1 - 24 \sum_{m=1}^{\infty} \frac{m x^m}{1 - x^m}$$
for Ramanujan's Eisenstein series. Then
$$\varphi(q)^4 = \frac{4P(q^4) - P(q)}{3}.$$ -/
public theorem ramanujanThetaRaw_self_pow_four_eq_eisenstein (q : ℂ) (hq : ‖q‖ < 1) :
    (φ q) ^ 4 = (4 * 𝐏 (q ^ 4) - 𝐏 q) / 3 := by
  have ht := hasSum_representationNumber_four_mul_pow q hq
  have hcoeff (n : ℕ) : (SumSquares.representationNumber 4 n : ℂ) * q ^ n =
      (if n = 0 then 1 else 0) +
      8 * ((σ 1 n : ℂ) * q ^ n) -
      32 * ((if 4 ∣ n then (σ 1 (n / 4) : ℂ) else 0) * q ^ n) := by
    by_cases hn : n = 0
    · subst n
      simp [four_zero]
    · rw [four_coefficient n hn, ite_eq_right hn]
      ring
  have hz : Summable (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) :=
    (hasSum_ite_eq 0 (1 : ℂ)).summable
  have hsum := hz.add ((sigma_summable q hq).mul_left 8)
  have he := ht.tsum_eq
  simp_rw [hcoeff] at he
  rw [hsum.tsum_sub ((restricted_sigma_summable q hq).mul_left 32), hz.tsum_add
    ((sigma_summable q hq).mul_left 8), tsum_ite_eq,
    tsum_mul_left, tsum_mul_left, restricted_sigma_tsum] at he
  rw [eisenstein_sigma q hq,
    eisenstein_sigma (q ^ 4) (f1_mul_f3_two_dissection.norm_pow_lt_one hq (by decide))]
  linear_combination -he

private lemma theta_one (q : ℂ) (hq : ‖q‖ < 1) :
    ramanujanThetaRaw 1 q = 2 * ψ q := by
  have hz : QPochhammer.qPochhammerInfRaw 1 q = 0 :=
    (QPochhammer.hasProd_qPochhammerInf 1 q hq).unique
      (hasProd_zero_of_exists_eq_zero ⟨0, by simp⟩)
  have ht : ramanujanThetaRaw (-1) (-q) = 0 := by
    rw [ramanujanThetaRaw_eq_qPochhammerInfRaw (by simpa using hq)]
    simp [hz]
  have h := (ramanujanTheta_entry30 1 q (by simpa using hq)).2.1
  simpa [ht] using h

private lemma phi_four_difference (q : ℂ) (hq : ‖q‖ < 1) :
    (φ q) ^ 4 - (φ (-q)) ^ 4 = 16 * q * (ψ (q ^ 2)) ^ 4 := by
  by_cases hq0 : q = 0
  · subst q
    simp
  have hsmall : ‖q * q‖ < 1 := by
    simpa only [← sq] using f1_mul_f3_two_dissection.norm_pow_lt_one hq two_ne_zero
  have he := ramanujanTheta_mul_add_mul_neg (a := q) (b := q) (c := q) (d := q) rfl hsmall
  have hp := ramanujanTheta_mul_of_mul_eq (a := q) (b := q) (c := q) (d := q)
    hq0 hsmall rfl
  have hpsi := (ramanujanTheta_entry30 (q ^ 2) (q ^ 2)
    (by rw [← sq, ← pow_mul];
        exact f1_mul_f3_two_dissection.norm_pow_lt_one hq (by decide : (4 : ℕ) ≠ 0))).1
  simp only [div_self hq0, ← sq, show q ^ 2 * q * q = q ^ 4 by ring,
    theta_one (q ^ 4) (f1_mul_f3_two_dissection.norm_pow_lt_one hq (by decide))] at hp
  simp only [← sq] at he
  rw [show q ^ 2 * (q ^ 2) ^ 2 = (q ^ 2) ^ 3 by ring,
    show (q ^ 2) ^ 2 * q ^ 2 = (q ^ 2) ^ 3 by ring,
    show q ^ 2 * q ^ 2 = q ^ 4 by ring] at hpsi
  have hd : (φ q) ^ 2 - (φ (-q)) ^ 2 = 8 * q * (ψ (q ^ 4)) ^ 2 := by
    linear_combination 2 * hp - he
  have hpsi' : (ψ (q ^ 2)) ^ 2 = φ (q ^ 2) * ψ (q ^ 4) := by
    simpa only [pow_two] using hpsi
  calc
    _ = ((φ q) ^ 2 - (φ (-q)) ^ 2) * ((φ q) ^ 2 + (φ (-q)) ^ 2) := by ring
    _ = 16 * q * (φ (q ^ 2) * ψ (q ^ 4)) ^ 2 := by rw [hd, he]; ring
    _ = _ := by rw [← hpsi']; ring

private lemma phi_psi_eisenstein (q : ℂ) (hq : ‖q‖ < 1) :
    (φ (q ^ 2)) ^ 4 + 4 * q * (ψ (q ^ 2)) ^ 4 =
      -(1 / 6) * (𝐏 q - 𝐏 (q ^ 2) + 2 * 𝐏 (q ^ 4) - 8 * 𝐏 (q ^ 8)) := by
  have hq2 := f1_mul_f3_two_dissection.norm_pow_lt_one hq two_ne_zero
  have h2 := ramanujanThetaRaw_self_pow_four_eq_eisenstein (q ^ 2) hq2
  have hpos := ramanujanThetaRaw_self_pow_four_eq_eisenstein q hq
  have hneg := ramanujanThetaRaw_self_pow_four_eq_eisenstein (-q) (by simpa using hq)
  have hd := phi_four_difference q hq
  rw [(by decide : Even 4).neg_pow, eisenstein_neg q hq] at hneg
  norm_num only [← pow_mul, Nat.reduceMul] at h2 hpos hneg hd ⊢
  linear_combination h2 + (hpos - hneg - hd) / 4

end Helpers

/-- **A theta identity for $\varphi(q)^2\varphi(q^{10})^2 + 5\varphi(q^2)^2\varphi(q^5)^2$.**
Let $q$ be a complex number with $|q| < 1$. Write $\varphi(x) = \sum_{n \in \mathbb{Z}} x^{n^2}$
and $\psi(x) = \sum_{n \ge 0} x^{n(n+1)/2}$ for Ramanujan's theta functions, and
$f_k = \prod_{m \ge 1} (1 - q^{km})$. Then
$$
\varphi(q)^2\varphi(q^{10})^2 + 5\varphi(q^2)^2\varphi(q^5)^2 = \varphi(q^2)^4 +
5\varphi(q^{10})^4 + 4q\psi(q^2)^4 + 20q^5\psi(q^{10})^4 + 16q^2 f_4^2 f_{20}^2 -
16q^3 \frac{f_4^5 f_{10} f_{40}^2}{f_2 f_8^2 f_{20}}.
$$

The power $q^3$ of the last term is not legible in the available text of the paper; it is the
one consistent with Theorem 1.1 and with Equation (3.13).

Source: K. R. Vasuki and P. Nagendra, *On Certain Quaternary Quadratic Forms*, INTEGERS 25
(2025), Article A24, Lemma 3.1. -/
public theorem phi_sq_phi_sq_ten_add_five_phi_sq_two_phi_sq_five
    (q : ℂ) (hq : ‖q‖ < 1) :
    (φ q) ^ 2 * (φ (q ^ 10)) ^ 2 + 5 * (φ (q ^ 2)) ^ 2 * (φ (q ^ 5)) ^ 2 =
      (φ (q ^ 2)) ^ 4 + 5 * (φ (q ^ 10)) ^ 4 + 4 * q * (ψ (q ^ 2)) ^ 4
        + 20 * q ^ 5 * (ψ (q ^ 10)) ^ 4 + 16 * q ^ 2 * (𝔣 (q ^ 4)) ^ 2 * (𝔣 (q ^ 20)) ^ 2
        - 16 * q ^ 3 * ((𝔣 (q ^ 4)) ^ 5 * 𝔣 (q ^ 10) * (𝔣 (q ^ 40)) ^ 2
          / (𝔣 (q ^ 2) * (𝔣 (q ^ 8)) ^ 2 * 𝔣 (q ^ 20)))
 := by
  have hA := phi_sq_mul_phi_sq_ten_eisenstein q hq
  have hB := phi_sq_two_mul_phi_sq_five_eisenstein q hq
  have hC := phi_psi_eisenstein q hq
  have hD := phi_psi_eisenstein (q ^ 5) (f1_mul_f3_two_dissection.norm_pow_lt_one hq (by decide))
  norm_num only [← pow_mul, Nat.reduceMul] at hA hB hC hD ⊢
  linear_combination hA + 5 * hB - hC - 5 * hD

end

end MetaMathlibExt
