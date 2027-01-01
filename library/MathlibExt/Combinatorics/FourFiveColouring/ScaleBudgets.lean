/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.NumericTracking
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize the concentration budgets before applying stability. The order-dependent
terms cost only a fixed $\eta^2$ fraction once $n$ is large. -/

@[expose] public section

namespace FourFiveColouring

namespace NumericTracking

open Finset Filter MeasuredRound SharedAsymptotic GroupedMoment

/-- **Absorption of radii and grouped cutoffs.** At scale $S$, every nonnegative $P$ with $\sqrt
nP\leq AS$ must give a logarithmic radius at most $vS$ for $0\leq V\leq ASP$. At each $k\leq4$ its
logarithmic cutoff must also be at most $4m+vS$ for every mean budget $m$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
structure Absorbs (n : ℕ) (S A v : ℝ) : Prop where
  /-- **Absorption of a Bernstein radius.** If $P\geq0$, $\sqrt nP\leq AS$ and $0\leq V\leq ASP$,
  the logarithmic Bernstein radius is at most $vS$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  radius : ∀ P V : ℝ, 0 ≤ P → Real.sqrt n * P ≤ A*S → 0 ≤ V → V ≤ A*S*P →
    StratumSurvival.radius (order n) P V ≤ v*S
  /-- **Absorption of a positive-pin cutoff.** If $P\geq0$, $\sqrt nP\leq AS$ and $k\leq4$, the
  logarithmic degree-$k$ cutoff with budgets $m,P$ is at most $4m+vS$.

  Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
  (§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived.
  -/
  cut : ∀ k ≤ 4, ∀ P m : ℝ, 0 ≤ P → Real.sqrt n * P ≤ A*S →
    cutoff k (order n) m P ≤ 4*m + v*S

/-- **Eventual absorption uniformly over large scales.** For $A\geq1$ and $v>0$, all sufficiently
large $n$ absorb the radii and cutoffs simultaneously for every $S\geq\sqrt n$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem absorbs_eventual {A v : ℝ} (a : 1 ≤ A) (p : 0 < v) :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℝ, Real.sqrt n ≤ S → Absorbs n S A v := by
  filter_upwards [budget a p] with n h S hs
  exact ⟨fun P V hp hc => (h S P hs hp hc).1 V, fun k hk P m hp hc => (h S P hs hp hc).2 k hk m⟩

private theorem powers {x b : ℝ} (x0 : 0 ≤ x) (xb : x ≤ b) (x1 : x ≤ 1) {a d : ℕ}
    (le : d ≤ a) : x^a ≤ b^d := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add]
  exact (mul_le_of_le_one_right (pow_nonneg x0 _) (pow_le_one₀ x0 x1)).trans
    (pow_le_pow_left₀ x0 xb _)

/-- **Same-grade error after absorption.** Take $K\geq1$, $0<\eta\leq1$, $n>0$ with $\sqrt n\leq
n$, and nonnegative $S,q,U,V,G,P,d_0$. Assume absorption at $(10K,\eta^2)$; $W,V\leq KS$, $qU\leq
K\eta S$, $qD\leq\min(1,K\eta)$, $qd_0\leq K\eta$, $\sqrt nP\leq KS$ and $GD\leq KS$. Then the
same-grade error is at most $(40K^3+10)\eta^2S$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem stay_small (n : ℕ) {q W U V P G d₀ S K η : ℝ} (a : 1 ≤ K) (s : 0 ≤ S)
    (p : 0 < η) (p' : η ≤ 1) (q0 : 0 ≤ q) (u0 : 0 ≤ U) (v0 : 0 ≤ V)
    (g0 : 0 ≤ G) (pp : 0 ≤ P) (d0 : 0 ≤ d₀) (absorb : Absorbs n S (10 * K) (η ^ 2))
    (nz : Real.sqrt n ≤ n) (hn : 0 < n)
    (w : W ≤ K * S) (v : V ≤ K * S) (u : q * U ≤ K * η * S)
    (qp : q * (ResidualProfile.D n) ≤ K * η) (qs : q * (ResidualProfile.D n) ≤ 1)
    (qb : q * d₀ ≤ K * η) (peak : Real.sqrt n * P ≤ K * S)
    (gp : G * (ResidualProfile.D n) ≤ K * S) :
    stayErr n q W U V P G d₀ ≤ (40 * K ^ 3 + 10) * η ^ 2 * S := by
  let D := (ResidualProfile.D n : ℝ)
  have k0 : 0 ≤ K := zero_le_one.trans a
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have k2 : K ≤ K^2 := le_self_pow₀ a (by decide : 2 ≠ 0)
  have k3 : K^2 ≤ K^3 := pow_le_pow_right₀ a (by decide)
  let X := K^3*η^2*S
  let Y := 4*X+η^2*S
  have vcap : q*U ≤ K*S := u.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right k0 p') s)
  have rad := absorb.radius P (q*P*U) pp (by linarith only [peak,mul_nonneg k0 s]) (by positivity)
    (by nlinarith only [mul_le_mul_of_nonneg_right vcap pp, mul_nonneg (mul_nonneg k0 s) pp])
  have bon := absorb.cut 2 (by decide) P (W*(q*d₀)^2) pp (by linarith only [peak,mul_nonneg k0 s])
  have bonM : W*(q*d₀)^2 ≤ X := (mul_le_mul w (pow_le_pow_left₀ (mul_nonneg q0 d0) qb 2)
    (sq_nonneg _) (mul_nonneg k0 s)).trans_eq (by dsimp [X]; ring)
  have re (k : ℕ) (lo : 2 ≤ k) (hi : k ≤ 4) : cutoff k (order n) (D^(k-1)*U*q^k) (k*P) ≤ Y := by
    have kr : (k:ℝ) ≤ 4 := by exact_mod_cast hi
    have cap : Real.sqrt n * (k*P) ≤ 10*K*S := by
      nlinarith only [mul_le_mul_of_nonneg_left peak (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_right kr (mul_nonneg k0 s),mul_nonneg k0 s]
    have e : k = (k-1)+1 := by omega
    have eq : D^(k-1)*U*q^k = q*U*(q*D)^(k-1) := by
      conv_lhs => rw [show q^k = q^(k-1)*q by conv_lhs => rw [e, pow_succ]]
      rw [mul_pow]; ring
    have pow : (q*D)^(k-1) ≤ K*η := by
      simpa only [pow_one] using powers (mul_nonneg q0 (Nat.cast_nonneg _)) qp qs (d := 1)
        (a := k-1) (by omega)
    have m := mul_le_mul u pow (pow_nonneg (mul_nonneg q0 (Nat.cast_nonneg _)) _) (by positivity)
    have kk := mul_le_mul_of_nonneg_right k3 (mul_nonneg (sq_nonneg η) s)
    have b := absorb.cut k hi (k*P) (D^(k-1)*U*q^k) (by positivity) cap
    rw [eq] at b ⊢; dsimp [Y,X]; nlinarith only [m,kk,b]
  have ex (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 4) : cutoff (k-1) (order n) (V*(q*D)^(k-1))
      ((V+G*k*D)/n) ≤ Y := by
    have kr : (k:ℝ) ≤ 4 := by exact_mod_cast hi
    have num : V+G*k*D ≤ 5*K*S := by
      nlinarith only [v,mul_le_mul_of_nonneg_right gp (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_right kr (mul_nonneg k0 s)]
    have nnum : 0 ≤ V+G*k*D := by dsimp [D]; positivity
    have cap : Real.sqrt n*((V+G*k*D)/n) ≤ 10*K*S := by
      rw [← mul_div_assoc, div_le_iff₀ pos]
      nlinarith only [mul_le_mul_of_nonneg_right nz nnum, mul_le_mul_of_nonneg_left num pos.le,
        mul_nonneg (mul_nonneg k0 s) pos.le]
    have pow := powers (mul_nonneg q0 (Nat.cast_nonneg (ResidualProfile.D n))) qp qs
      (d := 2) (a := k-1) (by omega)
    have m := mul_le_mul v pow (pow_nonneg (mul_nonneg q0 (Nat.cast_nonneg _)) _) (mul_nonneg k0 s)
    have b := absorb.cut (k-1) (by omega) _ (V*(q*D)^(k-1)) (div_nonneg nnum pos.le) cap
    dsimp [X,Y]; nlinarith only [m,b]
  have rsum : (∑ k ∈ ({2,3,4} : Finset ℕ), cutoff k (order n) (D^(k-1)*U*q^k) (k*P)) ≤ 3*Y := by
    refine (sum_le_sum fun k hk => re k (by simp only [mem_insert,mem_singleton] at hk; omega)
      (by simp only [mem_insert,mem_singleton] at hk; omega)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, show ({2,3,4} : Finset ℕ).card = 3 by decide]; norm_num
  have esum : (∑ k ∈ ({3,4} : Finset ℕ), cutoff (k-1) (order n) (V*(q*D)^(k-1))
      ((V+G*k*D)/n)) ≤ 2*Y := by
    refine (sum_le_sum fun k hk => ex k (by simp only [mem_insert,mem_singleton] at hk; omega)
      (by simp only [mem_insert,mem_singleton] at hk; omega)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, show ({3,4} : Finset ℕ).card = 2 by decide]; norm_num
  dsimp only [stayErr]; dsimp only [D,X,Y] at rsum esum bonM
  nlinarith only [rad,bon,bonM,rsum,esum,mul_nonneg (mul_nonneg (pow_nonneg k0 3) (sq_nonneg η)) s,
    mul_nonneg (sq_nonneg η) s]

end NumericTracking

end FourFiveColouring
