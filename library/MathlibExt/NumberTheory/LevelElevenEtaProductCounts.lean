/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic

/-!
# The conductor-eleven product and the prime point counts

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV, Exercise 9.14.
-/
open Finset Filter Topology MetaMathlibExt
open scoped PowerSeries.WithPiTopology
namespace PowerSeries
private abbrev S :=
  PowerSeries ℤ

private noncomputable abbrev D (f : S) :=
  X * derivative f

private lemma derivMul (f g : S) : D (f * g) = D f * g + f * D g := by
  simp only [D, Derivation.leibniz, smul_eq_mul]; ring

private noncomputable abbrev factor (k : ℕ) : S :=
  1 - X ^ k

private def hcoeff (k j : ℕ) : ℤ :=
  if j ≠ 0 ∧ k ∣ j then k else 0

private noncomputable abbrev H (k : ℕ) : S :=
  mk (hcoeff k)

private lemma dcoeff (f : S) (n : ℕ) : coeff n (D f) = (n : ℤ) * coeff n f := by
  cases n with
  | zero => simp [D, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [show D f = X ^ 1 * derivative f by rw [pow_one], coeff_X_pow_mul,
      coeff_derivative]
    push_cast; ring

private lemma factorDeriv (k : ℕ) (hk : k ≠ 0) : D (factor k) = -(H k * factor k) := by
  ext n; rw [dcoeff]
  simp only [factor, map_sub, coeff_one, coeff_X_pow, mul_sub, mul_one, map_neg,
    coeff_mul_X_pow', H, coeff_mk, hcoeff]
  by_cases e : n = k
  · subst n; simp [hk]
  · by_cases lt : n < k
    · by_cases nz : n = 0
      · subst n; simp [hk]
      · have nd : ¬k ∣ n := fun h => (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) h).not_gt lt
        simp [e, nz, nd, not_le.mpr lt]
    · have le : k ≤ n := by omega
      have nz : n ≠ 0 := by omega
      have ne : n - k ≠ 0 := by omega
      have dv : k ∣ n - k ↔ k ∣ n := by
        rw [← Nat.dvd_add_self_right (m := k) (n := n - k), Nat.sub_add_cancel le]
      simp [e, nz, ne, le, dv]

private noncomputable abbrev pref (k N : ℕ) : S :=
  ∏ i ∈ range N, factor (k * (i + 1))

private noncomputable abbrev lam (k N : ℕ) : S :=
  ∑ i ∈ range N, H (k * (i + 1))

private lemma prefDeriv {k : ℕ} (hk : k ≠ 0) (N : ℕ) :
    D (pref k N) = -(pref k N * lam k N) := by
  induction N with
  | zero => simp [pref, lam, D]
  | succ N ih =>
    rw [show pref k (N + 1) = pref k N * factor (k * (N + 1)) from prod_range_succ ..,
      show lam k (N + 1) = lam k N + H (k * (N + 1)) from sum_range_succ .., derivMul, ih,
      factorDeriv _ (Nat.mul_ne_zero hk (by omega))]
    ring

private noncomputable abbrev eta (N : ℕ) : S :=
  X * (pref 1 N) ^ 2 * (pref 11 N) ^ 2

private noncomputable abbrev full : S :=
  X * (qEulerProduct 1) ^ 2 * (qEulerProduct 11) ^ 2

private lemma etaDeriv (N : ℕ) : D (eta N) = eta N * (1 - 2 * (lam 1 N + lam 11 N)) := by
  have dx : D (X : S) = X := by simp [D]
  dsimp only [eta]
  simp only [pow_two, derivMul, dx, prefDeriv (by decide : 1 ≠ 0),
    prefDeriv (by decide : 11 ≠ 0)]
  ring

private lemma prefLim {k : ℕ} (hk : k ≠ 0) :
    Tendsto (pref k) atTop (𝓝 (qEulerProduct k)) := by
  apply Multipliable.tendsto_prod_tprod_nat; simp only [factor, sub_eq_add_neg]
  apply WithPiTopology.multipliable_one_add_of_tendsto_order_atTop_nhds_top
  apply ENat.tendsto_nhds_top_iff_natCast_lt.mpr; intro n
  filter_upwards [eventually_ge_atTop n] with m hm; rw [order_neg, order_X_pow]
  norm_cast; nlinarith [Nat.pos_of_ne_zero hk]

private lemma etaLim : Tendsto eta atTop (𝓝 full) :=
  (tendsto_const_nhds.mul ((prefLim (by decide : 1 ≠ 0)).pow 2)).mul
    ((prefLim (by decide : 11 ≠ 0)).pow 2)

private def sigma (n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors, (d : ℤ)

private def weight (j : ℕ) :=
  sigma j + if 11 ∣ j then 11 * sigma (j / 11) else 0

private lemma lamCoeff (n k N : ℕ) (hk : k ≠ 0) (hn : n ≤ N) :
    coeff n (lam k N) = if k ∣ n then (k : ℤ) * sigma (n / k) else 0 := by
  simp only [lam, map_sum, H, coeff_mk, hcoeff]; by_cases nz : n = 0
  · subst n; simp [sigma]
  · by_cases dv : k ∣ n
    · rw [ite_eq_left dv]; obtain ⟨m, rfl⟩ := dv
      have mp : m ≠ 0 := by rintro rfl; simp at nz
      rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hk)]
      simp only [Nat.mul_dvd_mul_iff_left (Nat.pos_of_ne_zero hk), Nat.cast_mul]
      rw [← sum_filter]; unfold sigma; rw [mul_sum]
      refine sum_bij' (fun i _ => i + 1) (fun d _ => d - 1) ?_ ?_ ?_ ?_ ?_ <;> intro i hi
      · have z := (mem_filter.mp hi).2; exact Nat.mem_divisors.mpr ⟨z.2, mp⟩
      · obtain ⟨d, _⟩ := Nat.mem_divisors.mp hi
        have l := Nat.le_of_dvd (Nat.pos_of_ne_zero mp) d
        have p := Nat.pos_of_mem_divisors hi
        have mm : m ≤ k * m := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk)
        exact
          mem_filter.mpr
            ⟨mem_range.mpr (by omega), nz, by simpa only [Nat.sub_add_cancel p] using d⟩
      · omega
      · exact Nat.sub_add_cancel (Nat.pos_of_mem_divisors hi)
      · rfl
    · rw [ite_eq_right dv]; apply sum_eq_zero; intro i hi
      exact ite_eq_right (fun h => dv (dvd_trans (dvd_mul_right k _) h.2))

private lemma continuousD : Continuous (fun f : S => D f) := by
  rw [continuous_iff_continuousAt]; intro f
  rw [ContinuousAt, WithPiTopology.tendsto_iff_coeff_tendsto]; intro n
  simpa only [dcoeff] using
    ((WithPiTopology.continuous_coeff ℤ n).tendsto f).const_mul (n : ℤ)

private lemma logDerivative : D full = full * (1 - 2 * mk weight) := by
  have L : Tendsto (fun N => lam 1 N + lam 11 N) atTop (𝓝 (mk weight)) := by
    rw [WithPiTopology.tendsto_iff_coeff_tendsto]; intro n
    apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop n] with N h
    rw [map_add, lamCoeff _ _ _ (by decide : 1 ≠ 0) h,
      lamCoeff _ _ _ (by decide : 11 ≠ 0) h, coeff_mk]
    simp [weight]
  apply
    tendsto_nhds_unique (continuousD.continuousAt.tendsto.comp etaLim)
      ((etaLim.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul L))).congr'
        (Eventually.of_forall fun N => (etaDeriv N).symm))

private lemma initial : coeff 0 full = 0 ∧ coeff 1 full = 1 := by
  have cc (k : ℕ) (hk : 1 ≤ k) := constantCoeff_qEulerProduct hk; constructor
  · simp [full, coeff_zero_eq_constantCoeff]
  · rw [show full = X ^ 1 * (qEulerProduct 1 ^ 2 * qEulerProduct 11 ^ 2) by
        unfold full
        rw [pow_one, mul_assoc],
      show 1 = 0 + 1 by decide, coeff_X_pow_mul, coeff_zero_eq_constantCoeff, map_mul,
      map_pow, map_pow, cc 1 (by decide), cc 11 (by decide)]
    decide

private lemma recurrence (n : ℕ) :
    ((n : ℤ) - 1) * coeff n full =
      -2 * ∑ i ∈ range n, weight (i + 1) * coeff (n - (i + 1)) full := by
  have eq := congrArg (coeff n) logDerivative
  rw [dcoeff, mul_sub, mul_one,
    show full * (2 * mk weight) = (2 : S) * (mk weight * full) by ring,
    show (2 : S) = C (2 : ℤ) by simp, map_sub, coeff_C_mul, coeff_mul n (mk weight) full,
    Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (mk weight) * coeff j full),
    sum_range_succ'] at eq
  simp only [coeff_mk] at eq; have z : weight 0 = 0 := by simp [weight, sigma]
  rw [z, zero_mul, add_zero] at eq; linear_combination eq

private def data : List ℤ :=
  [0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4, 4, -1, -4, -2, 4, 0, 2, 2, -2, -1, 0,
    -4, -8, 5, -4, 0, 2, 7]

private lemma dataCheck :
    ∀ n : Fin 32,
      2 ≤ n.val →
        ((n.val : ℤ) - 1) * data.getD n.val 0 =
          -2 * ∑ i ∈ range n.val, weight (i + 1) * data.getD (n.val - (i + 1)) 0 :=
  by decide +kernel

private lemma tableOK (n : ℕ) (hn : n < 32) : coeff n full = data.getD n 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · exact initial.1
    rcases n with _ | n
    · exact initial.2
    let j := n + 2; have pos : (j : ℤ) - 1 ≠ 0 := by dsimp [j]; omega
    apply mul_left_cancel₀ pos
    rw [recurrence, dataCheck ⟨j, hn⟩ (by change 2 ≤ n + 2; omega)]; congr 1
    apply sum_congr rfl; intro i hi
    rw [ih _ (by have le := mem_range.mp hi; omega) (by omega)]

private noncomputable abbrev cardPts (p : ℕ) [NeZero p] :=
  Nat.card (Option { v : ZMod p × ZMod p // v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ^ 2 + 16 })

private def affineList (p : ℕ) [NeZero p] :=
  (univ : Finset (ZMod p × ZMod p)).filter fun v => v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ^ 2 + 16

private lemma cardModel (p : ℕ) [NeZero p] : cardPts p = (affineList p).card + 1 := by
  rw [cardPts, Finite.card_option, Nat.card_eq_fintype_card]
  simp [affineList, Fintype.card_subtype]

private lemma primeCheck3 : ((affineList 3).card + 1 : ℤ) + data.getD 3 0 = 3 + 1 := by
  decide +kernel

private lemma primeCheck5 : ((affineList 5).card + 1 : ℤ) + data.getD 5 0 = 5 + 1 := by
  decide +kernel

private lemma primeCheck7 : ((affineList 7).card + 1 : ℤ) + data.getD 7 0 = 7 + 1 := by
  decide +kernel

private lemma primeCheck11 : ((affineList 11).card + 1 : ℤ) + data.getD 11 0 = 11 + 1 :=
  by decide +kernel

private lemma primeCheck13 : ((affineList 13).card + 1 : ℤ) + data.getD 13 0 = 13 + 1 :=
  by decide +kernel

private lemma primeCheck17 : ((affineList 17).card + 1 : ℤ) + data.getD 17 0 = 17 + 1 :=
  by decide +kernel

private lemma primeCheck19 : ((affineList 19).card + 1 : ℤ) + data.getD 19 0 = 19 + 1 :=
  by decide +kernel

private lemma primeCheck23 : ((affineList 23).card + 1 : ℤ) + data.getD 23 0 = 23 + 1 :=
  by decide +kernel

private lemma primeCheck29 : ((affineList 29).card + 1 : ℤ) + data.getD 29 0 = 29 + 1 :=
  by decide +kernel

private lemma primeCheck31 : ((affineList 31).card + 1 : ℤ) + data.getD 31 0 = 31 + 1 :=
  by decide +kernel

set_option maxRecDepth 4096 in
private lemma counts (p : ℕ) [Fact p.Prime] (lo : 3 ≤ p) (hi : p ≤ 31) :
    (cardPts p : ℤ) + data.getD p 0 = (p : ℤ) + 1 := by
  have hp := (Fact.out : p.Prime)
  have e :
    p = 3 ∨
      p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
    interval_cases p <;>
      first
      | decide +kernel
      | exact (by decide +kernel : ¬Nat.Prime _) hp |>.elim
  rw [cardModel, Nat.cast_add, Nat.cast_one]
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primeCheck3
  · exact primeCheck5
  · exact primeCheck7
  · exact primeCheck11
  · exact primeCheck13
  · exact primeCheck17
  · exact primeCheck19
  · exact primeCheck23
  · exact primeCheck29
  · exact primeCheck31

/-- **The conductor-eleven eta product and the point-count test.** Write
$q\prod_{n\ge1}(1-q^n)^2(1-q^{11n})^2=\sum_{n\ge1}c_nq^n$. Starting from $c_1=1$, each $c_n$ with
$n\ge2$ is determined by the preceding coefficients, the divisor sums $\sigma(m)$ for $m\le n$ and
the sums $\sigma(m/11)$ for the multiples $m\le n$ of eleven. For every odd prime through
thirty-one, adding the prime-index coefficient to the number of projective points on
$y^2=x^3-4x^2+16$ over $\mathbb F_p$ gives one more than the prime. The count includes the point at
infinity and, at eleven, the singular point of the reduced cubic.

Source: posed as an exercise in J. S. Milne, [*Elliptic
Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second edition, IV, Exercise 9.14(a–c),
p. 157. The recurrence and the extension of the finite check through thirty-one are derived
here.
-/
public theorem level_eleven_eta_product_recurrence_and_prime_point_counts :
    let F : ℤ⟦X⟧ := X * (qEulerProduct 1) ^ 2 * (qEulerProduct 11) ^ 2
    let M (n : ℕ) := coeff n F
    let σ (n : ℕ) : ℤ := ∑ d ∈ n.divisors, (d : ℤ)
    M 0 = 0 ∧
      M 1 = 1 ∧
        (∀ n : ℕ,
            2 ≤ n →
              ((n : ℤ) - 1) * M n =
                -2 *
                  ∑ i ∈ range n,
                    (σ (i + 1) + (if 11 ∣ i + 1 then 11 * σ ((i + 1) / 11) else 0)) *
                      M (n - (i + 1))) ∧
          (∀ n : Fin 32,
              M n.val =
                ([0, 1, -2, -1, 2, 1, 2, -2, 0, -2, -2, 1, -2, 4, 4, -1, -4, -2, 4, 0, 2,
                        2, -2, -1, 0, -4, -8, 5, -4, 0, 2, 7] :
                      List ℤ).getD
                  n.val 0) ∧
            ∀ (p : ℕ) [Fact p.Prime],
              3 ≤ p →
                p ≤ 31 →
                  (Nat.card
                          (Option
                            { v : ZMod p × ZMod p //
                              v.2 ^ 2 = v.1 ^ 3 - 4 * v.1 ^ 2 + 16 }) :
                        ℤ) +
                      M p =
                    (p : ℤ) + 1 := by
  intro F M σ
  exact
    ⟨initial.1, initial.2, fun n _ => recurrence n, fun i => tableOK i.val i.isLt,
      fun p _ lo hi =>
      (by rw [show M p = data.getD p 0 from tableOK p (by omega)]; exact counts p lo hi)⟩


end PowerSeries
