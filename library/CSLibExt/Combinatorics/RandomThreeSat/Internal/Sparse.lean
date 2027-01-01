/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.RandomThreeSat.Internal.TrailBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sparse matching limit

For background on random binary clauses with prescribed literal degrees, see Cooper, Frieze
and Sorkin (2007). The sufficient condition used here follows directly from the preceding
trail count, without invoking a separate threshold theorem.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.RandomThreeSatWanted.Internal

noncomputable section

open Finset Occupancy Filter Topology

private theorem root_window {N n : ℕ} (hN : 1 ≤ N) (hn : N ^ 8 ≤ n) :
    ∃ k : ℕ, N ≤ k ∧ k^8 ≤ n ∧ n ≤ (2*k)^8 := by
  let p (k : ℕ) := k^8 ≤ n
  have h₀ : N ≤ n := (Nat.le_self_pow (by decide : 8 ≠ 0) N).trans hn
  let K := Nat.findGreatest p n
  have hK : N ≤ K := Nat.le_findGreatest h₀ hn
  refine ⟨K,hK,Nat.findGreatest_spec (P := p) h₀ hn,?_⟩
  by_contra! h
  have hs : (K+1)^8 ≤ n := (Nat.pow_le_pow_left (by omega : K+1 ≤ 2*K) 8).trans h.le
  have he := (Nat.le_self_pow (by decide : 8 ≠ 0) (K+1)).trans hs
  exact Nat.findGreatest_is_greatest (P := p) (Nat.lt_succ_self K) he hs

private theorem root_limits {M C s r δ ε : ℝ} (hM : 0 < M) (hC : 0 < C) (hs : 0 < s)
    (hr : 0 ≤ r) (hr' : r < 1) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ K : ℕ, 0 < (n : ℝ) ∧ M * n < (2 : ℝ)^K ∧
      2*((K : ℝ)+1) ≤ δ*n ∧
      C*n/(s*n)^2 * (r^K * (C*n)^2 + (K : ℝ)^5) ≤ ε := by
  have h₁ : Tendsto (fun k : ℕ => (256*M)*((k:ℝ)^8/2^k)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1 : ℝ) < 2)).const_mul
      (256*M)
  have h₂ : Tendsto (fun k : ℕ => C/s^2 *
      (256*C^2*((k:ℝ)^8*r^k) + 1/(k:ℝ))) atTop (𝓝 0) := by
    have hx := (tendsto_pow_const_mul_const_pow_of_lt_one 8 hr hr').const_mul (256*C^2)
    have hy : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using (hx.add hy).const_mul (C/s^2)
  have he : ∀ᶠ k : ℕ in atTop, 4/δ ≤ (k : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (((eventually_ge_atTop 1).and he).and (((tendsto_order.1 h₁).2 1 zero_lt_one).and
      ((tendsto_order.1 h₂).2 ε hε)))
  have hN' := (hN N le_rfl).1.1
  filter_upwards [eventually_ge_atTop (N^8)] with n hn
  obtain ⟨k,hk,hlo,hhi⟩ := root_window hN' hn
  obtain ⟨⟨hk₁,hδk⟩,ha,hb⟩ := hN k hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hk₀ : (0 : ℝ) < k := zero_lt_one.trans_le hk'
  have hl : (k : ℝ)^8 ≤ n := by exact_mod_cast hlo
  have hu : (n : ℝ) ≤ (2*k:ℝ)^8 := by exact_mod_cast hhi
  have hn' : (0 : ℝ) < n := (pow_pos hk₀ _).trans_le hl
  refine ⟨k,hn',?_,?_,?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at ha
    exact (mul_le_mul_of_nonneg_left hu hM.le).trans_lt (by linarith)
  · have hsmall := (pow_le_pow_right₀ hk' (by decide : 2 ≤ 8)).trans hl
    rw [div_le_iff₀ hδ] at hδk
    nlinarith only [hk',mul_le_mul_of_nonneg_right hδk hk₀.le,
      mul_le_mul_of_nonneg_left hsmall hδ.le]
  · refine le_trans ?_ hb.le
    have hsmall := (pow_le_pow_right₀ hk' (by decide : 6 ≤ 8)).trans hl
    have ht : (k : ℝ)^5 / n ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ hn' hk₀, one_mul, ← pow_succ]
      exact hsmall
    calc
      _ = C/s^2 * (n * C^2 * r^k + (k:ℝ)^5/n) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add (le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hu (sq_nonneg C)) (pow_nonneg hr _))
              (by ring_nf; exact le_rfl)) ht

private theorem choose_gap {a c L : ℝ} (_ha : 0 ≤ a) (_hc : 0 ≤ c) (ht : 0 < 2 * a + 3 * c)
    (_hL : 0 < L) (hgap : (2 * a + 6 * c) * L < (2 * a + 3 * c) ^ 2) :
    ∃ δ : ℝ, 0 < δ ∧ 0 < 2*a + 3*c - 6*δ ∧
      (2*a + 6*c + 6*δ)*L < (2*a + 3*c - 6*δ)^2 := by
  have hg : Continuous (fun d : ℝ => (2*a + 3*c - 6*d)^2 - (2*a + 6*c + 6*d)*L) := by fun_prop
  have hh : Continuous (fun d : ℝ => 2*a + 3*c - 6*d) := by fun_prop
  have h₁ := hg.continuousAt (x := 0) |>.eventually (lt_mem_nhds (by
    simpa only [mul_zero, sub_zero, add_zero] using sub_pos.mpr hgap :
      0 < (2*a + 3*c - 6*0)^2 - (2*a + 6*c + 6*0)*L))
  have h₂ := hh.continuousAt (x := 0) |>.eventually (lt_mem_nhds (by
    linarith : 0 < 2*a + 3*c - 6*0))
  have hd₀ : ∀ᶠ d : ℝ in 𝓝[>] (0 : ℝ), 0 < d := self_mem_nhdsWithin
  obtain ⟨d,hd,hg',hh'⟩ := (hd₀.and ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨d,hd,hh',sub_pos.mp hg'⟩

-- The sparse matching estimate holds with a base-two exponential moment.
theorem sparse_two : SparseMatching 2 := by
  intro a c L ha hc ht hL hgap M hM ε hε
  obtain ⟨δ,hδ,hs,hg⟩ := choose_gap ha hc ht hL hgap
  let s := 2*a + 3*c - 6*δ
  let C := 2*a + 6*c + 6*δ
  have hC : 0 < C := by unfold C; positivity
  let r := C*L/s^2
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : r < 1 := (div_lt_one (pow_pos hs 2)).mpr hg
  refine ⟨δ,hδ,?_⟩
  filter_upwards [root_limits hM hC hs hr hr' hδ hε] with n hn
  obtain ⟨K,hn',hM',hk,he⟩ := hn
  intro F hv hm h₂ h₃ hp
  have hd (v : Fin n) : F.degree v ≤ K := by
    have hpow : (2 : ℝ)^F.degree v ≤ M*n := by
      rw [F.degree_eq]
      exact (single_le_sum (f := fun w : Fin n => expWeight 2 (count F.label (w,true))
        (count F.label (w,false)))
            (fun _ _ => by unfold expWeight; positivity) (mem_univ v)).trans hm
    by_contra! hh
    exact hM'.not_ge ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hh.le).trans hpow)
  have heat : F.S = 2 * F.num 2 + 3 * F.num 3 := (F.num_identity hv).symm
  rw [abs_le] at h₂ h₃
  have hA : F.A ≤ C*n := by
    rw [Frame.A_eq hv]; unfold C
    nlinarith [h₂.2,h₃.2]
  have hS : F.S ≤ C*n := by unfold C; nlinarith [h₂.2,h₃.2]
  have hb : s*n + 2*((K:ℝ)+1) ≤ F.S := by unfold s; nlinarith [h₂.1,h₃.1]
  have hgap' : F.A * F.pairs ≤ r * (s*n)^2 := by
    refine (mul_le_mul hA hp F.pairs_nonneg (by positivity)).trans ?_
    change C*n*(n*L) ≤ C*L/s^2*(s*n)^2
    have hs' : 0 < s := hs
    field_simp
    exact le_rfl
  have hsn : 0 ≤ F.S := Nat.cast_nonneg _
  refine (Frame.failure_bound hv hd hr hr'.le (mul_pos hs hn') hgap' hb).trans (le_trans ?_ he)
  have hAn := F.A_nonneg
  gcongr

end

end MathlibExt.Combinatorics.RandomThreeSatWanted.Internal
