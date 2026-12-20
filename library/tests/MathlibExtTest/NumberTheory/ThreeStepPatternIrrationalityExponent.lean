/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeStepPatternApproximation
import MathlibExt.NumberTheory.ThreeStepPatternIrrationalityExponent
import MathlibExt.NumberTheory.ThueSiegelRoth
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.RingTheory.Algebraic.Basic

open Filter MetaMathlibExt

-- Independently compute [0; 1, 1, 1] = 2/3 and the next denominator 8.
example :
    let q := threeStepPatternDen 1 (fun _ => 1)
    let x := ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))
    let r : ℚ := 2 / 3
    (GenContFract.of x).convs 3 = (r : ℝ) ∧ r.den = q 3 ∧ (GenContFract.of x).dens 4 = q 4 ∧
      0 < |x - (r : ℝ)| ∧ |x - (r : ℝ)| ≤ 1 / 24 := by
  intro q x r
  let g := GenContFract.of x
  have hq₂ : q 2 = 2 := by
    have h := congrArg (fun l : List ℕ => l[2]?) threeStepPatternDen_one_one
    simpa [q] using h
  have hq₃ : q 3 = 3 := by
    have h := congrArg (fun l : List ℕ => l[3]?) threeStepPatternDen_one_one
    simpa [q] using h
  have hq₄ : q 4 = 8 := by
    have h := congrArg (fun l : List ℕ => l[4]?) threeStepPatternDen_one_one
    simpa [q] using h
  obtain ⟨-, hhead, hfirst, hblocks⟩ :=
    threeStepPattern_alternatingSeries_contFract 1 (fun _ => 1) (fun _ => Nat.zero_lt_one)
  change g.h = 0 at hhead
  obtain ⟨h₁, h₂, h₃⟩ := hblocks 0
  change g.partDens.get? 3 = some (((1 : ℕ) : ℝ) * (q 2 : ℝ) ^ (1 : ℕ)) at h₃
  have step {n : ℕ} {b : ℝ} (h : g.partDens.get? n = some b) :
      g.s.get? n = some ⟨1, b⟩ := by
    obtain ⟨gp, hg, hb⟩ := GenContFract.exists_s_b_of_partDen h
    have ha : gp.a = 1 := GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hg)
    simpa [← ha, ← hb] using hg
  have e₀ : g.s.get? 0 = some ⟨1, 1⟩ := step (by simpa using hfirst)
  have e₁ : g.s.get? 1 = some ⟨1, 1⟩ := step h₁
  have e₂ : g.s.get? 2 = some ⟨1, 1⟩ := step h₂
  have e₃ : g.s.get? 3 = some ⟨1, 2⟩ := step (by simpa [hq₂] using h₃)
  have c₀ : g.conts 0 = ⟨0, 1⟩ := by rw [GenContFract.zeroth_cont_eq_h_one, hhead]
  have c₁ : g.conts 1 = ⟨1, 1⟩ := by rw [GenContFract.first_cont_eq e₀, hhead]; norm_num
  have c₂ : g.conts 2 = ⟨1, 2⟩ := by rw [GenContFract.conts_recurrence e₁ c₀ c₁]; norm_num
  have c₃ : g.conts 3 = ⟨2, 3⟩ := by rw [GenContFract.conts_recurrence e₂ c₁ c₂]; norm_num
  have c₄ : g.conts 4 = ⟨5, 8⟩ := by rw [GenContFract.conts_recurrence e₃ c₂ c₃]; norm_num
  have hconv : g.convs 3 = (r : ℝ) := by
    rw [GenContFract.conv_eq_conts_a_div_conts_b, c₃]
    norm_num [r]
  refine ⟨hconv, ?_, ?_, ?_, ?_⟩
  · rw [hq₃]
    apply Int.ofNat.inj
    change (((2 / 3 : ℚ).den : ℕ) : ℤ) = 3
    simpa only [Int.cast_ofNat] using
      Rat.den_div_eq_of_coprime (a := 2) (b := 3) (by decide) (by decide)
  · rw [GenContFract.den_eq_conts_b, c₄, hq₄]
    norm_num
  · apply abs_sub_pos.mpr
    intro hx
    obtain ⟨n, hn⟩ := (GenContFract.terminates_iff_rat x).2 ⟨r, hx⟩
    have hstop : g.TerminatedAt (3 * n + 1) := GenContFract.terminated_stable (by omega) hn
    have hnone := GenContFract.terminatedAt_iff_partDen_none.mp hstop
    have hone : g.partDens.get? (3 * n + 1) = some 1 := (hblocks n).1
    rw [hone] at hnone
    contradiction
  · have hnt : ¬ g.TerminatedAt 3 := by
      rw [GenContFract.terminatedAt_iff_s_none, e₃]
      simp
    have h := GenContFract.abs_sub_convs_le hnt
    rw [hconv, GenContFract.den_eq_conts_b, GenContFract.den_eq_conts_b, c₃, c₄] at h
    norm_num at h ⊢
    exact h

private noncomputable def ξ : ℝ :=
  let q := threeStepPatternDen 2 (fun _ => 1)
  ∑' i : ℕ, (-1 : ℝ) ^ i / ((q i : ℝ) * q (i + 1))

-- With ω identically one, all log ratios are zero, including at the initial index.
private theorem constant_log_limsup :
    Filter.limsup (fun n : ℕ => ((Real.log (1 : ℝ) /
      Real.log (threeStepPatternDen 2 (fun _ => 1) (3 * n)) : ℝ) : EReal)) atTop = 0 := by
  simp

example : (4 : EReal) ≤ 4 + Filter.limsup (fun n : ℕ => ((Real.log (1 : ℝ) /
    Real.log (threeStepPatternDen 2 (fun _ => 1) (3 * n)) : ℝ) : EReal)) atTop := by
  rw [constant_log_limsup, add_zero]

-- At β = 2 and ω = 1, the reduced convergents with denominator d > 4 have
-- nonzero error at most 4/d⁴, strictly less than 1/d³.
private theorem cubic_approximants (N : ℕ) :
    ∃ r : ℚ, N < r.den ∧ ξ ≠ (r : ℝ) ∧ |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ (3 : ℕ) := by
  let n := max N 4 + 1
  have hn : 1 ≤ n := by omega
  obtain ⟨r, -, hd, hne, herr⟩ :=
    threeStepPattern_exists_rat_approximation 2 (fun _ => 1) (fun _ => by decide) n hn
  have hN : N < r.den := by omega
  have hd₄ : (4 : ℝ) < r.den := by exact_mod_cast (show 4 < r.den by omega)
  refine ⟨r, hN, sub_ne_zero.mp (abs_pos.mp hne), herr.trans_lt ?_⟩
  norm_num only [Nat.cast_one, one_mul, Nat.reduceAdd, Nat.reducePow, show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
  rw [show (r.den : ℝ) ^ 4 = (r.den : ℝ) ^ 3 * r.den by ring,
    div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  calc
    _ < (r.den : ℝ) * (r.den : ℝ) ^ 3 := mul_lt_mul_of_pos_right hd₄ (by positivity)
    _ = _ := mul_comm _ _

private theorem cubic_liouville : LiouvilleWith 3 ξ := by
  refine ⟨1, frequently_atTop.2 fun N => ?_⟩
  obtain ⟨r, hr, hne, herr⟩ := cubic_approximants N
  refine ⟨r.den, hr.le, r.num, ?_, ?_⟩
  · simpa only [Rat.cast_def] using hne
  · rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    simpa only [Rat.cast_def] using herr

example : LiouvilleWith 3 ξ := cubic_liouville

-- The cubic approximants contradict Roth at ε = 1 without using the exponent theorem.
example : Transcendental ℤ ξ := by
  intro halgInt
  have halg : IsAlgebraic ℚ ξ := halgInt.extendScalars (by
    intro a b hab
    exact_mod_cast hab)
  have hirr := cubic_liouville.irrational (by norm_num)
  have hS := MathlibExt.NumberTheory.ThueSiegelRothWanted.thue_siegel_roth ξ halg hirr 1 (by norm_num)
  obtain ⟨N, hN⟩ := (hS.image Rat.den).bddAbove
  obtain ⟨r, hr, -, herr⟩ := cubic_approximants N
  have hmem : r ∈ {s : ℚ | |ξ - (s : ℝ)| < 1 / (s.den : ℝ) ^ (2 + (1 : ℝ))} := by
    change |ξ - (r : ℝ)| < 1 / (r.den : ℝ) ^ (2 + (1 : ℝ))
    rw [show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    exact herr
  exact hr.not_ge (hN (Set.mem_image_of_mem Rat.den hmem))

-- Public client at an exponent strictly below the independently computed bound 4.
example : LiouvilleWith 3 ξ := by
  refine (threeStepPattern_irrationalityExponent 2 (by decide) (fun _ => 1)
    (fun _ => by decide)).1 3 ?_
  simp only [Nat.cast_one, constant_log_limsup, add_zero]
  change ((3 : ℝ) : EReal) < ((2 + 2 : ℝ) : EReal)
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)
