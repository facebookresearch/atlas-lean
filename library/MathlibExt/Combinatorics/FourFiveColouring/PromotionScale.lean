/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ScaleBudgets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative bounds at the receiving scale, rather than at the larger source-row scale. -/

@[expose] public section

namespace FourFiveColouring

namespace NumericTracking

open Finset TrackedRows SharedAsymptotic GroupedMoment MeasuredRound

private theorem power_rate {x a : ℝ} (xp : 0 ≤ x) (xs : x ≤ 1) (xa : x ≤ a) {j : ℕ} (hj : 0 < j) :
    x ^ j ≤ a := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ]; exact (mul_le_of_le_one_left xp (pow_le_one₀ xp xs)).trans xa

/-- **Promotion error at its receiving scale.** Suppose $K\geq1$, $n\geq1$, $0<\eta\leq1$,
$S,q,W\geq0$ and absorption holds at $(40K,\eta^2)$. If $qW\leq K\eta S$, $qD\leq\min(1,K\eta)$
and $\sqrt n(P+1)\leq KS$ for the grade-$j$ slot cap $P$, the promotion error is at most
$(300K^2+10)\eta^2 S$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem prom_small (n j : ℕ) {W S K η q : ℝ} (s : 0 ≤ S) (k0 : 1 ≤ K) (p : 0 < η) (p' : η ≤ 1)
    (q0 : 0 ≤ q) (wp : 0 ≤ W) (absorb : Absorbs n S (40 * K) (η ^ 2)) (hn : 1 ≤ n)
    (w : q * W ≤ K * η * S) (rate : q * ResidualProfile.D n ≤ K * η)
    (qs : q * ResidualProfile.D n ≤ 1) (peak : Real.sqrt n * ((slotCap n j : ℝ) + 1) ≤ K * S) :
    promErr n j q W ≤ (300 * K ^ 2 + 10) * η ^ 2 * S := by
  let P := (slotCap n j : ℝ)
  let D := (ResidualProfile.D n : ℝ)
  let d := (SquareProxy.D n : ℝ)
  let z := Real.sqrt (n:ℝ)
  let r := order n
  have np : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have zn : 1 ≤ z := Real.one_le_sqrt.mpr np
  have zz : z ≤ n := by
    apply Real.sqrt_le_iff.mpr; constructor <;> nlinarith only [np, sq_nonneg ((n:ℝ)-1)]
  have dp : 0 ≤ D := Nat.cast_nonneg _
  have dp' : 0 ≤ d := Nat.cast_nonneg _
  have le : d ≤ D := Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by decide :
    696 + 5*SquareCodegrees.constant ≤ 696 + 21*SquareCodegrees.constant))
  have rd := (mul_le_mul_of_nonneg_left le q0).trans qs
  have rd' := (mul_le_mul_of_nonneg_left le q0).trans rate
  have kp := zero_le_one.trans k0
  have sp : 0 ≤ P := Nat.cast_nonneg _
  have ksp := mul_nonneg kp s
  have zg : z*P ≤ K*S :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (zero_le_one.trans zn)).trans peak
  have pg : P ≤ K*S := (le_mul_of_one_le_left sp zn).trans zg
  have raw : q*W ≤ K*S := w.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right kp p') s)
  let X := K^2*η^2*S
  have marked : q*W*(q*D) ≤ X := (mul_le_mul w rate (mul_nonneg q0 dp) (by positivity)).trans_eq
    (by dsimp [X]; ring)
  have X0 : 0 ≤ X := by dsimp [X]; positivity
  let m := ((3-j : ℕ):ℝ)*W
  have three : ((3-j : ℕ):ℝ) ≤ 3 := by exact_mod_cast Nat.sub_le 3 j
  have qm : q*m ≤ 3*(q*W) := by
    dsimp [m]; nlinarith only [mul_le_mul_of_nonneg_right three (mul_nonneg q0 wp)]
  have rad := absorb.radius (P+1) (q*(P+1)*m) (by positivity) (by linarith only [peak,ksp])
    (by dsimp [m]; positivity) (by
      have h : 0 ≤ P + 1 := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right qm h, mul_le_mul_of_nonneg_right raw h,
        mul_nonneg ksp h])
  let Y := 36*X + η^2*S
  have rej (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 4) : cutoff k r (D^(k-1)*m*q^k) (k*P) ≤ Y := by
    have e : k = k-1+1 := by omega
    have eq : D^(k-1)*m*q^k = q*m*(q*D)^(k-1) := by
      conv_lhs => rw [show q^k = q^(k-1)*q by conv_lhs => rw [e,pow_succ]]
      rw [mul_pow]; ring
    have kr : (k : ℝ) ≤ 4 := by exact_mod_cast hi
    have pin : z * (k * P) ≤ 40 * K * S := by
      nlinarith only [mul_le_mul_of_nonneg_left zg (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_right kr ksp, ksp]
    rw [eq]
    refine (absorb.cut k hi (k*P) _ (by positivity) pin).trans ?_
    have pow := power_rate (mul_nonneg q0 dp) qs le_rfl (j := k-1) (by omega)
    have m0 : 0 ≤ m := by dsimp [m]; positivity
    dsimp only [Y]
    nlinarith only [mul_le_mul qm pow (pow_nonneg (mul_nonneg q0 dp) _) (by positivity),marked,X0]
  have hign (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 4) : cutoff k r (q*(9*W*(q*D)^(k-1)))
      (q*((9*W+3*P*k*D)/n)+k*(3*P)) ≤ Y := by
    have kr : (k : ℝ) ≤ 4 := by exact_mod_cast hi
    have b1 := mul_le_mul_of_nonneg_right qs (mul_nonneg sp (Nat.cast_nonneg k))
    have b2 := mul_le_mul_of_nonneg_right kr sp
    have num : q*(9*W+3*P*k*D) ≤ 21*K*S := by nlinarith only [raw,b1,b2,pg]
    have cap : z*(q*((9*W+3*P*k*D)/n)) ≤ 21*K*S := by
      rw [← mul_div_assoc, ← mul_div_assoc,div_le_iff₀ (zero_lt_one.trans_le np)]
      nlinarith only [mul_le_mul_of_nonneg_left num (Nat.cast_nonneg n),
        mul_le_mul_of_nonneg_right zz (show 0 ≤ q*(9*W+3*P*k*D) by positivity)]
    have cut := absorb.cut k hi (q*((9*W+3*P*k*D)/n)+k*(3*P)) (q*(9*W*(q*D)^(k-1)))
      (by positivity) (by
      nlinarith only [cap,mul_le_mul_of_nonneg_left zg (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_right kr ksp,ksp])
    have pow := power_rate (mul_nonneg q0 dp) qs le_rfl (j := k-1) (by omega)
    dsimp only [Y]; nlinarith only [cut,marked,mul_le_mul_of_nonneg_left pow (mul_nonneg q0 wp)]
  have pair : cutoff 2 r (W*3*(3*(SquareProxy.D n) : ℕ)*q^2)
      (q*(3*SquareProxy.D n*slotCap n j+3*(SquareProxy.D n*slotCap n j) : ℕ)+2*P) ≤ Y := by
    push_cast
    change cutoff 2 r (W*3*(3*d)*q^2) (q*(3*d*P+3*(d*P))+2*P) ≤ Y
    have cut := absorb.cut 2 (by decide) (q*(3*d*P+3*(d*P))+2*P) (W*3*(3*d)*q^2) (by positivity) (by
      nlinarith only [zg,ksp,mul_le_mul_of_nonneg_right rd (show 0 ≤ z*P by positivity)])
    dsimp only [Y]
    nlinarith only [cut,marked,mul_le_mul_of_nonneg_left le (show 0 ≤ q^2*W by positivity)]
  have summax {I : Finset ℕ} (f : ℕ → ℝ) (h : ∀ k ∈ I, f k ≤ Y) : (∑ k ∈ I, f k) ≤ I.card*Y :=
    (sum_le_sum h).trans_eq (by simp)
  have rr := summax _ (I := ({2,3,4} : Finset ℕ)) (fun k hk => rej k
    (by simp only [mem_insert,mem_singleton] at hk; omega)
    (by simp only [mem_insert,mem_singleton] at hk; omega))
  have hh := summax _ (I := ({3,4} : Finset ℕ)) (fun k hk => hign k
    (by simp only [mem_insert,mem_singleton] at hk; omega)
    (by simp only [mem_insert,mem_singleton] at hk; omega))
  rw [show ({2,3,4} : Finset ℕ).card = 3 by decide] at rr
  rw [show ({3,4} : Finset ℕ).card = 2 by decide] at hh
  dsimp only [promErr]; dsimp only [r,P,m,D,Y,d,X] at rr hh pair rad X0
  push_cast at rr hh pair ⊢
  nlinarith only [rr,hh,pair,rad,X0,mul_nonneg (sq_nonneg η) s]

end NumericTracking

end FourFiveColouring
