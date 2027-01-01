/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.LikelyPath
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Vanishing budgets uniformly for all future measured values at the specified scales. -/

@[expose] public section

namespace FourFiveColouring

namespace NumericTracking

open Filter Finset GroupedMoment MeasuredRound SharedAsymptotic

private noncomputable def amplification (r : ℕ) := 10000 * ((r : ℝ) + 1)^4

private theorem small_log :
    Tendsto (fun n : ℕ => amplification (order n) / Real.sqrt n) atTop (nhds 0) := by
  have loglim : Tendsto (fun n : ℕ => Real.log (n : ℝ)^4 / Real.sqrt n) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) (s := 1/2) (by norm_num)).tendsto_div_nhds_zero
    simpa [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_natCast] using
      h.comp tendsto_natCast_atTop_atTop
  have lim := loglim.const_mul (10000*12^4 : ℝ)
  rw [mul_zero] at lim
  apply squeeze_zero' (Eventually.of_forall fun n => by dsimp [amplification]; positivity) _ lim
  have grow : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow.eventually_ge_atTop 1] with n hn
  have h : (order n : ℝ) < 10 * Real.log (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  dsimp [amplification]
  rw [show (10000:ℝ)*12^4 * (Real.log (n:ℝ)^4 / Real.sqrt n) =
    10000 * (12 * Real.log (n:ℝ))^4 / Real.sqrt n by ring]
  gcongr; linarith

private theorem slack_le (r k : ℕ) (hk : k ≤ 4) {P : ℝ} (hp : 0 ≤ P) :
    slack k r P ≤ amplification r * P := by
  have max : (k*r+1 : ℕ) ≤ 4*r+4 := by nlinarith only [Nat.mul_le_mul_right r hk]
  have exp := (pow_le_pow_left₀ (by positivity : 0 ≤ ((k*r+1:ℕ):ℝ))
    (show ((k*r+1:ℕ):ℝ) ≤ 4*((r:ℝ)+1) by exact_mod_cast (by omega : k*r+1 ≤ 4*(r+1))) k).trans
    (pow_le_pow_right₀ (show 1 ≤ 4*((r:ℝ)+1) by have hr := Nat.cast_nonneg (α := ℝ) r; linarith) hk)
  have mul := mul_le_mul (show ((k+1 : ℕ):ℝ) ≤ 5 by exact_mod_cast (show k+1 ≤ 5 by omega))
    exp (by positivity) (by norm_num)
  rw [slack,← mul_assoc]; apply mul_le_mul_of_nonneg_right _ hp
  exact mul.trans (by dsimp [amplification];
                      nlinarith only [pow_nonneg (by positivity : 0 ≤ (r:ℝ)+1) 4])

/-- **Uniform absorption of logarithmic fluctuations.** For $A\geq1$ and $v>0$, eventually in $n$,
uniformly for $S\geq\sqrt n$, $P\geq0$ and $\sqrt nP\leq AS$, every logarithmic Bernstein radius
with $0\leq V\leq ASP$ is at most $vS$. For all $k\leq4$ and real $m$, the logarithmic grouped
cutoff is at most $4m+vS$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation here is derived. -/
theorem budget {A v : ℝ} (a : 1 ≤ A) (hv : 0 < v) : ∀ᶠ n : ℕ in atTop,
    let z := Real.sqrt n
    let r := order n
    ∀ S P : ℝ, z ≤ S → 0 ≤ P → z * P ≤ A * S →
      (∀ V : ℝ, 0 ≤ V → V ≤ A * S * P → StratumSurvival.radius r P V ≤ v*S) ∧
      (∀ k ≤ 4, ∀ m : ℝ, cutoff k r m P ≤ 4*m + v*S) := by
  let h := min (v / (16*(A+1))) (v^2/(32*(A+1)^2))
  have A0 : 0 < A := zero_lt_one.trans_le a
  have h0 : 0 < h := lt_min (by positivity) (by positivity)
  filter_upwards [small_log.eventually_lt_const h0, eventually_ge_atTop 1] with n tiny hn
  intro z r S P hs hp hP
  have nz : 1 ≤ z := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have pos : 0 < z := zero_lt_one.trans_le nz
  have s0 := pos.le.trans hs
  have R (r : ℕ) : 1 ≤ amplification r ∧ (r : ℝ)*Real.log 4 ≤ amplification r := by
    have r0 := Nat.cast_nonneg (α := ℝ) r
    have l4 : Real.log 4 ≤ 4 := (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)).trans
      (by norm_num)
    have pow := le_self_pow₀ (by linarith : 1 ≤ (r:ℝ)+1) (by decide : 4 ≠ 0)
    dsimp [amplification]; constructor <;> nlinarith only [pow,r0,mul_le_mul_of_nonneg_left l4 r0]
  have amp0 := zero_le_one.trans (R r).1
  have lim : amplification r ≤ h*z := ((div_lt_iff₀ pos).mp tiny).le
  have one : (1:ℝ) ≤ h*S := (R r).1.trans (lim.trans (mul_le_mul_of_nonneg_left hs h0.le))
  have cap : amplification r * P ≤ h*A*S := by
    calc
      _ ≤ h*(z*P) := (mul_le_mul_of_nonneg_right lim hp).trans_eq (mul_assoc ..)
      _ ≤ _ := (mul_le_mul_of_nonneg_left hP h0.le).trans_eq (mul_assoc ..).symm
  have lin : 16*h*(A+1) ≤ v := by
    have le := (le_div_iff₀ (by positivity)).mp (min_le_left (v/(16*(A+1))) (v^2/(32*(A+1)^2)))
    dsimp [h]; linarith only [le]
  have quad : 32*h*(A+1)^2 ≤ v^2 := by
    have le := (le_div_iff₀ (by positivity)).mp (min_le_right (v/(16*(A+1))) (v^2/(32*(A+1)^2)))
    dsimp [h]; linarith only [le]
  constructor
  · intro V hV bV
    let u := (r:ℝ)*Real.log 4
    have up : 0 ≤ u := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
    have pu : P*u ≤ h*A*S := (mul_le_mul_of_nonneg_left (R r).2 hp).trans
      ((mul_comm P (amplification r)).le.trans cap)
    have sq : Real.sqrt (2*V*u) ≤ v*S/2 := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have m1 := mul_le_mul_of_nonneg_right bV up
      have m2 := mul_le_mul_of_nonneg_left pu (mul_nonneg A0.le s0)
      have m3 := mul_le_mul_of_nonneg_right quad (sq_nonneg S)
      nlinarith only [m1,m2,m3,mul_nonneg (mul_nonneg h0.le A0.le) (sq_nonneg S),
        mul_nonneg h0.le (sq_nonneg S),mul_nonneg (mul_nonneg h0.le (sq_nonneg A)) (sq_nonneg S)]
    change Real.sqrt _ + P*u + 1 ≤ _
    nlinarith only [sq,pu,one,mul_le_mul_of_nonneg_right lin s0,mul_nonneg hv.le s0]
  · intro k hk m
    have s := (slack_le r k hk hp).trans cap
    dsimp [cutoff]; nlinarith only [s,one,mul_le_mul_of_nonneg_right lin s0,mul_nonneg hv.le s0]

end NumericTracking

end FourFiveColouring
