/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two-adic exponential of four to precision 128 -/

namespace MetaMathlibExt
open Filter Topology PadicInt
local instance taeofm1Inst1 : Fact (Nat.Prime 2) := ⟨by decide⟩
private abbrev K := ℚ_[2]
private lemma normP : ‖(2:K)‖=1/2 := by simpa using Padic.norm_p (p:=2)
private lemma bound {x : K} {d n m k : ℕ} (hm : m ≠ 0) (X : ‖x‖ = (2 : ℝ) ^ (-(d : ℤ)))
    (H : k + multiplicity 2 m ≤ d * n) : ‖x^n/(m:K)‖≤(2:ℝ)^(-(k:ℤ)) := by
  rw [norm_div,norm_pow,X,Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hm),
    Padic.valuation_natCast,← zpow_natCast,← zpow_mul,Nat.cast_ofNat,
    ← zpow_sub₀ (by norm_num : (2:ℝ)≠0)]
  apply zpow_le_zpow_right₀ (by norm_num : (1:ℝ)≤2)
  have h' : (k:ℤ)+multiplicity 2 m ≤ (d:ℤ)*n := by exact_mod_cast H
  linarith

private lemma sums (f : ℕ → K)
    (B : ∀ n, 0 < n → ‖f n‖ ≤ (2 : ℝ) ^ (-((n / 2 : ℕ) : ℤ))) : Summable f := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  have T : Tendsto (fun n : ℕ ↦ n/2) atTop atTop :=
    tendsto_atTop_atTop.mpr (fun a ↦ ⟨2*a,by intro k h; omega⟩)
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun n hn ↦ B n hn)
  simp only [zpow_neg,zpow_natCast,← inv_pow]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2:ℝ)⁻¹<1)).comp T

private lemma tail (f : ℕ → K) (n : ℕ) (h : ∀ j, n ≤ j → ‖f j‖ ≤ (2 : ℝ) ^ (-7 : ℤ)) :
    ‖∑' i : ℕ, f (i+n)‖≤(2:ℝ)^(-7:ℤ) := (IsUltrametricDist.norm_tsum_le _).trans
      (ciSup_le (fun i ↦ h _ (by omega)))

private lemma residue (x : K) (a : ℕ) (H : ‖x - a‖ ≤ (2 : ℝ) ^ (-7 : ℤ)) :
    ∃ z : ℤ_[2], (z:K)=x ∧ toZModPow 7 z=a := by
  have A : ‖(a:K)‖≤1 := by exact_mod_cast Padic.norm_int_le_one (p:=2) (a:ℤ)
  let z : ℤ_[2] := ⟨x,by
    rw [← sub_add_cancel x (a:K)]; apply (Padic.nonarchimedean ..).trans
    exact max_le (H.trans (by norm_num)) A⟩
  refine ⟨z,rfl,?_⟩; rw [← map_natCast (toZModPow 7) a,← sub_eq_zero,← map_sub,
    ← RingHom.mem_ker,ker_toZModPow,← norm_le_pow_iff_mem_span_pow]
  exact H

/-- **The two-adic exponential of four is 77 modulo 128.**
In the factorial series for the exponential the first five terms sum to $103/3$.
Every subsequent term lies in $128\mathbb Z_2$, and the term at index four has order five.

Source: K. Conrad, [*Infinite series in p-adic fields*](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf),
Example 4.3, p. 15. -/
public theorem two_adic_exponential_of_four_modulo_128 :
    let f (n : ℕ) : ℚ_[2] := 4^n/n.factorial
    Summable f ∧ (∑ n ∈ Finset.range 5, f n)=103/3 ∧ ‖f 4‖=1/32 ∧
    (∀ n ≥ 5, ‖f n‖≤1/128) ∧
    ∃ z : ℤ_[2], (z:ℚ_[2])=NormedSpace.exp 4 ∧ toZModPow 7 z=77 := by
  let f (n : ℕ) : K := 4^n/n.factorial
  have X : ‖(4:K)‖=(2:ℝ)^(-(2:ℤ)) := by
    rw [show (4:K)=2^2 by norm_num,norm_pow]; rw [normP]; norm_num
  have val (n k : ℕ) (h : k+multiplicity 2 n.factorial ≤ 2*n) :=
    bound (Nat.factorial_ne_zero n) X h
  have sum : Summable f :=
    sums f (fun n hn ↦ val n _ (by have := multiplicity_factorial_le 2 n; omega))
  have cut (n : ℕ) (n5 : 5≤n) : ‖f n‖≤(2:ℝ)^(-7:ℤ) := by
    apply val n 7; by_cases h : n=5
    · subst n; have V : ¬4 ≤ multiplicity 2 (Nat.factorial 5) := by
        rw [← multiplicity_dvd_iff_le (Nat.factorial_ne_zero 5)]; decide
      omega
    · have B := multiplicity_factorial_lt_of_ne_zero 2 (by omega : n≠0); omega
  have fin : ∑ n ∈ Finset.range 5, f n=(103/3:K) := by
    norm_num [f,Finset.sum_range_succ,Nat.factorial]
  have last : f 4=(32/3:K) := by norm_num [f,Nat.factorial]
  have three : ‖(3:K)‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 2 3)
  have diff : ‖(103/3:K)-77‖≤(2:ℝ)^(-7:ℤ) := by
    rw [show (103/3:K)-77= -(2^7/3) by norm_num,norm_neg,norm_div,norm_pow,three]
    rw [normP]; norm_num
  have B := tail f 5 cut
  have ex : NormedSpace.exp (4:K)=∑' n, f n := by rw [NormedSpace.exp_eq_tsum_div]
  refine ⟨sum,fin,?_,fun n h ↦ (cut n h).trans (by norm_num),?_⟩
  · change ‖f 4‖=1/32; rw [last,show (32:K)=2^5 by norm_num,norm_div,norm_pow,three]
    rw [normP]; norm_num
  · apply residue (NormedSpace.exp (4:K)) 77
    rw [ex,← sum.sum_add_tsum_nat_add 5,fin,add_sub_right_comm]
    exact (Padic.nonarchimedean ..).trans (max_le diff B)

end MetaMathlibExt
