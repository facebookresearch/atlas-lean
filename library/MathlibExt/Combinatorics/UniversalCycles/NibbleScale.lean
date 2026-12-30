/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Numerical parameters for polynomially many nibble tests
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Collision loss coefficient.** For natural tile size bound $k$, set $C_k=2k(k+1)((4k+1)/\log
2+1)$ as a real number, with the natural logarithm. It is zero at $k=0$ and depends on neither
the marking rate, the precision nor the number of rounds.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; coefficient for collision certificates)][glockKuhnLoOsthus2023]. -/
@[expose] public noncomputable def collisionCoefficient (k : ℕ) : ℝ :=
  2 * k * (k + 1) * ((4 * k + 1) / Real.log 2 + 1)

private theorem poly_tail (d : ℕ) (b : ℝ) (hb : 0 < b) : ∃ N : ℕ, ∀ n ≥ N,
    3 * (n : ℝ)^d * (2 * Real.exp (-(b * n))) < 1 := by
  have grow : Filter.Tendsto (fun n : ℕ ↦ b * (n : ℝ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hb tendsto_natCast_atTop_atTop
  have limit := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp grow).const_mul (6 / b^d)
  obtain ⟨N,good⟩ := Filter.eventually_atTop.mp (limit.eventually_lt_const
    (show 6 / b^d * 0 < 1 by simp))
  refine ⟨N,fun n hn ↦ ?_⟩
  have le := good n hn
  change 6 / b^d * ((b * (n : ℝ))^d * Real.exp (-(b*n))) < 1 at le
  rw [mul_pow] at le
  apply lt_of_eq_of_lt _ le; field_simp; ring

private theorem tilt (K C W u : ℝ) (hk : 0 < K) (hc : 0 < C) (hw : 0 ≤ W) (hu : 0 < u) :
    ∃ c : ℝ, 0 < c ∧ c * K ≤ 1 ∧ c * (K * C) ≤ 1 ∧ c * W ≤ u/2 := by
  let A := 1 + K + K*C + W
  have ap : 0 < A := by dsimp only [A]; positivity
  let c := min 1 (u/2) / A
  have cp : 0 < c := div_pos (lt_min zero_lt_one (half_pos hu)) ap
  have total : c * A = min 1 (u/2) := div_mul_cancel₀ _ ap.ne'
  have le (x : ℝ) (h : x ≤ A) := mul_le_mul_of_nonneg_left h cp.le
  refine ⟨c,cp,?_,?_,?_⟩
  · exact (le K (by dsimp only [A]; nlinarith [mul_pos hk hc])).trans
      (total.le.trans (min_le_left ..))
  · exact (le (K*C) (by dsimp only [A]; linarith)).trans (total.le.trans (min_le_left ..))
  · exact (le W (by dsimp only [A]; nlinarith [mul_pos hk hc])).trans
      (total.le.trans (min_le_right ..))

private theorem cutoff (k n : ℕ) (η γ : ℝ) (hp : 0 < η) (hn : 1 ≤ η ^ 2 * n)
    (hγ : 0 ≤ γ) (le : γ ≤ η) : ∃ s : ℕ,
    Real.exp (k * (η + γ) ^ 2 * n) / 2 ^ s ≤ Real.exp (-(η ^ 2 * n)) ∧
    ((2 * k * (k + 1) * s : ℕ) : ℝ) ≤ collisionCoefficient k * η ^ 2 * n := by
  let A := (4 * (k : ℝ) + 1) / Real.log 2
  have logp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ap : 0 ≤ A := div_nonneg (by positivity) logp.le
  let s := ⌈A * η ^ 2 * n⌉₊
  have bot : A * η ^ 2 * n ≤ (s : ℝ) := Nat.le_ceil _
  have top : (s : ℝ) ≤ A * η ^ 2 * n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have exactA : A * Real.log 2 = 4 * k + 1 := div_mul_cancel₀ _ logp.ne'
  have lk := mul_le_mul_of_nonneg_right bot logp.le
  have base : (A * η ^ 2 * n) * Real.log 2 = (4 * k + 1) * η ^ 2 * n := by
    rw [← exactA]; ring
  rw [base] at lk
  refine ⟨s,?_,?_⟩
  · rw [show (2 : ℝ)^s = Real.exp ((s : ℝ) * Real.log 2) by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num)], ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have sq := mul_self_le_mul_self (add_nonneg hp.le hγ) (show η + γ ≤ 2 * η by linarith)
    have scaled := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg k))
      (Nat.cast_nonneg (α := ℝ) n)
    nlinarith
  · have sup : (s : ℝ) ≤ (A + 1) * η ^ 2 * n := by linarith
    push_cast; dsimp only [collisionCoefficient]; change _ ≤ 2 * k * (k + 1) * (A + 1) * η ^ 2 * n
    apply (mul_le_mul_of_nonneg_left sup (by positivity : (0:ℝ) ≤ 2 * k * (k + 1))).trans_eq
    ring

/-- **Numerical scales for one nibble round.** For $k>0$, natural $d$ and $\eta,C,\xi>0$ there
exist $0<\gamma\le\eta$ and $N>0$. For each $n\ge N$, put $z=C/n$, $h=k-1$, $g=\eta+\gamma$.
There exist $t_r,t_s,B\ge0$ and natural $s$ with $t_r k z\le1$, $t_s k\le1$, $2(zhg+h\gamma+h^2
z)+\xi/2\le\xi$ and $zg+\gamma+z+\xi/2\le\xi$. The three quantities $2\exp(2t_r^2kzhg-t_r\xi/2)$,
$2\exp(t_s^2kng-t_s\xi n/2)$ and $\exp(kg^2n)/2^s$ are at most $B$, with $3n^dB<1$. The numerical
collision threshold satisfies $2k(k+1)s\le C_k\eta^2 n$, where $C_k=2k(k+1)((4k+1)/\log 2+1)$.
This chooses parameters; it does not assert a marking outcome or a bound on realized waste.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nibble; finite-size parameters)][glockKuhnLoOsthus2023]. -/
public theorem nibble_round_scales (k d : ℕ) (hk : 0 < k) (η C ξ : ℝ) (hη : 0 < η)
    (hc : 0 < C) (hx : 0 < ξ) : ∃ γ : ℝ, 0 < γ ∧ γ ≤ η ∧ ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
    let z := C / n
    let h := ((k - 1 : ℕ) : ℝ)
    ∃ tr ts B : ℝ, ∃ s : ℕ, 0 ≤ tr ∧ 0 ≤ ts ∧ 0 ≤ B ∧ tr * (k * z) ≤ 1 ∧ ts * k ≤ 1 ∧
      2 * (z * (h * (η + γ)) + (h * γ + h ^ 2 * z)) + ξ/2 ≤ ξ ∧
      z * (η + γ) + (γ + z) + ξ/2 ≤ ξ ∧
      2 * Real.exp (tr ^ 2 * (k * z) * (2 * (h * (η + γ))) - tr * (ξ/2)) ≤ B ∧
      2 * Real.exp (ts ^ 2 * k * (n * (η + γ)) - ts * (ξ/2 * n)) ≤ B ∧
      Real.exp (k * (η + γ) ^ 2 * n) / 2 ^ s ≤ B ∧ 3 * (n : ℝ) ^ d * B < 1 ∧
      ((2 * k * (k + 1) * s : ℕ) : ℝ) ≤ collisionCoefficient k * η ^ 2 * n := by
  let h := ((k - 1 : ℕ) : ℝ)
  have hn : 0 ≤ h := Nat.cast_nonneg _
  let D := 2 * (h * (η + 1) + h + h ^ 2) + (η + 3)
  have dp : 0 < D := by dsimp only [D]; positivity
  let γ := min (min η 1) ((ξ/2) / D)
  have gp : 0 < γ := lt_min (lt_min hη zero_lt_one) (div_pos (half_pos hx) dp)
  have ge : γ ≤ η := (min_le_left ..).trans (min_le_left η 1)
  have g1 : γ ≤ 1 := (min_le_left ..).trans (min_le_right η 1)
  have gd : γ * D ≤ ξ / 2 := (le_div_iff₀ dp).mp (min_le_right ..)
  let U := (k : ℝ) * C * (2 * (h * (η + γ)))
  let V := (k : ℝ) * (η + γ)
  have up : 0 ≤ U := by dsimp only [U]; positivity
  have vp : 0 ≤ V := by dsimp only [V]; positivity
  obtain ⟨c,cp,cscale,croot,cv⟩ := tilt k C (U + V) (ξ/2) (by exact_mod_cast hk) hc
    (add_nonneg up vp) (half_pos hx)
  let b := min (η ^ 2) (c * (ξ/2) / 2)
  have bp : 0 < b := lt_min (sq_pos_of_pos hη) (by positivity)
  obtain ⟨M,budget⟩ := poly_tail d b bp
  obtain ⟨N,big⟩ := exists_nat_gt (max (C/γ) (1/η^2))
  refine ⟨γ,gp,ge,max M N + 1,Nat.succ_pos _,?_⟩
  intro n large z hv
  have np : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have lower : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
  have zsmall : z ≤ γ := (div_le_iff₀ np).mpr (by
    have tmp := (div_le_iff₀ gp).mp ((le_max_left ..).trans (big.le.trans lower)); linarith)
  have norm : 1 ≤ η^2 * n := by
    have tmp := (div_le_iff₀ (sq_pos_of_pos hη)).mp
      ((le_max_right ..).trans (big.le.trans lower)); linarith
  obtain ⟨s,tail,loss⟩ := cutoff k n η γ hη norm gp.le ge
  let B := 2 * Real.exp (-(b * n))
  have uni (x : ℝ) (le : x ≤ -(b * n)) : 2 * Real.exp x ≤ B :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr le) (by norm_num)
  have cb : b ≤ c * (ξ/2) / 2 := min_le_right ..
  have bu := mul_le_mul_of_nonneg_left (show U ≤ U + V by linarith) cp.le
  have bv := mul_le_mul_of_nonneg_left (show V ≤ U + V by linarith) cp.le
  have rate (x : ℝ) (good : c * x ≤ ξ/2/2) : (c^2*x - c*(ξ/2)) * n ≤ -(b*n) := by
    have bound := mul_le_mul_of_nonneg_left good cp.le
    have neg : c^2*x - c*(ξ/2) ≤ -b := by nlinarith
    simpa only [neg_mul] using mul_le_mul_of_nonneg_right neg np.le
  have first := rate U (bu.trans cv)
  have second := rate V (bv.trans cv)
  refine ⟨c*n,c,B,s,mul_nonneg cp.le np.le,cp.le,by dsimp only [B]; positivity,?_,cscale,
    ?_,?_,uni _ ?_,uni _ ?_,?_,budget n (by omega),loss⟩
  · have eq : c * n * (k * z) = c * (k * C) := by dsimp only [z]; field_simp
    exact eq.symm ▸ croot
  · change 2 * (z * (h * (η + γ)) + (h * γ + h^2*z)) + ξ/2 ≤ ξ
    have q := mul_le_mul_of_nonneg_right zsmall (mul_nonneg hn (add_nonneg hη.le gp.le))
    have t := mul_le_mul_of_nonneg_left zsmall (sq_nonneg h)
    dsimp only [D] at gd
    nlinarith [mul_le_mul_of_nonneg_left g1 (mul_nonneg gp.le hn), mul_pos gp hη]
  · have q := mul_le_mul_of_nonneg_right zsmall (add_nonneg hη.le gp.le)
    have x := mul_le_mul_of_nonneg_left g1 gp.le
    have y : 0 ≤ γ * (h * (η + 1) + h + h^2) := by positivity
    dsimp only [D] at gd; nlinarith
  · change (c*n)^2 * (k*z) * (2*(h*(η+γ))) - (c*n)*(ξ/2) ≤ _
    have eq : (c*n)^2 * (k*z) * (2*(h*(η+γ))) - (c*n)*(ξ/2) = (c^2*U-c*(ξ/2))*n := by
      dsimp only [z,U]; field_simp
    exact eq ▸ first
  · dsimp only [V] at second; convert second using 1; ring
  · have bη : b ≤ η^2 := min_le_left ..
    apply tail.trans; dsimp only [B]
    have le := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right bη np.le))
    linarith [Real.exp_pos (-(b * n))]

end MathlibExt.Combinatorics.UniversalCycles
