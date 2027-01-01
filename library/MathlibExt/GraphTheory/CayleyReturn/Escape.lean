/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.Spread
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite spreading at geometrically spaced radii

Let `S` be a finite set with `Steps (insert 1 S)`, and let `T ≥ 1` and `u ≥ 2` be natural
numbers. The spreading argument uses `|(insert 1 S) ^ (v^12)| ≥ v^30` at every scale
`v = T * u^i` for natural `i`. It bounds from below any common upper bound on the energy along
`S` over all finite domains of a finitely supported function at most one everywhere and equal to
one at the identity.
-/

public section

open Finset
open scoped Pointwise

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G] [DecidableEq G] {S C : Finset G} {f : G → ℝ}
  {T u : ℕ} {E : ℝ}

private lemma scale_lower (hT : 1 ≤ T) (hu : 2 ≤ u) (i : ℕ) : 2 ^ i ≤ T * u ^ i :=
  (Nat.pow_le_pow_left hu i).trans (Nat.le_mul_of_pos_left _ hT)

private lemma ratio (hT : 1 ≤ T) (hu : 2 ≤ u) (i : ℕ) :
    (((T * u ^ (i+1)) ^ 12 : ℕ) : ℝ) * √(1 / (((T * u ^ i) ^ 30 : ℕ) : ℝ) * E) ≤
      (u:ℝ)^12 * (1/2)^i * √E := by
  let v := ((T * u^i : ℕ) : ℝ)
  have hv : (2:ℝ)^i ≤ v := by unfold v; exact_mod_cast scale_lower hT hu i
  have hp : 0 < v := lt_of_lt_of_le (by positivity) hv
  have h1 : 1 ≤ v := le_trans (one_le_pow₀ (by norm_num)) hv
  have h3 : (2:ℝ)^i ≤ v^3 := hv.trans (le_self_pow₀ h1 (by decide))
  rw [pow_succ u i, ← mul_assoc, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow]
  change (v * (u:ℝ)) ^ 12 * √(1 / v ^ 30 * E) ≤ _
  rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one,
    show v^30 = (v^15)^2 by ring, Real.sqrt_sq (by positivity)]
  calc
    _ = (u:ℝ)^12 * (1/v^3) * √E := by field_simp
    _ ≤ _ := by rw [one_div_pow]; gcongr

private lemma spread (hs : Steps (insert 1 S)) (hT : 1 ≤ T) (hu : 2 ≤ u)
    (hv : ∀ i : ℕ, (T * u^i)^30 ≤ #((insert 1 S) ^ ((T * u^i)^12)))
    (hf : ∀ B, energy S B f ≤ E) (i : ℕ) :
    ∃ (F : Finset G) (p : G → ℝ), Mass F p ∧ (∀ x, p x ≤ 1 / (((T * u^i)^30 : ℕ) : ℝ)) ∧
      f 1 - (∑ x ∈ F, p x * f x) ≤
        ((T:ℝ)^12 + (2 - 2 * (1/2)^i) * (u:ℝ)^12) * √E := by
  let A := fun i ↦ (insert 1 S) ^ ((T * u^i)^12)
  have hadv {F p} (hp : Mass (G := G) F p) (i : ℕ) (x : G) :
      avg (A i) p x ≤ 1 / (((T * u^i)^30 : ℕ) : ℝ) := by
    refine (hp.avg_bound _ _).trans (one_div_le_one_div_of_le ?_ ?_)
    · have hu' : 0 < u := by omega
      positivity
    · exact_mod_cast hv i
  induction i with
  | zero =>
    have hp := mass_point (G := G) (A := {1}) (by simp)
    refine ⟨_,_,hp.avg (hs.pow ((T * u^0)^12)), hadv hp 0, ?_⟩
    have h := spread_cost hp (M := 1) (fun x ↦ (le_abs_self _).trans (hp.bound x)) hf hs (T^12)
    simpa [point] using h
  | succ i ih =>
    obtain ⟨F,p,hp,hm,hcost⟩ := ih
    refine ⟨_,_,hp.avg (hs.pow ((T * u^(i+1))^12)), hadv hp (i+1), ?_⟩
    have h := (spread_cost hp hm hf hs ((T * u^(i+1))^12)).trans (ratio hT hu i)
    rw [pow_succ (1/2 : ℝ)]
    linarith only [hcost,h]

omit [Group G] [DecidableEq G] in
private lemma light (hc : ∀ x ∉ C, f x = 0) (hf : ∀ x, f x ≤ 1)
    {F : Finset G} {p : G → ℝ} (hp : Mass F p) {v : ℕ} (hv : 2 * C.card < v)
    (hm : ∀ x, p x ≤ 1 / (v : ℝ)) : ∑ x ∈ F, p x * f x ≤ 1 / 2 := by
  classical
  have hv' : (2:ℝ) * C.card < v := by exact_mod_cast hv
  calc
    _ ≤ ∑ x ∈ F, if x ∈ C then 1/(v:ℝ) else 0 := by
      apply sum_le_sum
      intro x _
      split
      · exact (mul_le_of_le_one_right (hp.nonneg _) (hf x)).trans (hm x)
      · rename_i hx; simp [hc x hx]
    _ = ((F ∩ C).card:ℝ) * (1/v) := by rw [sum_ite_mem, sum_const, nsmul_eq_mul]
    _ ≤ (C.card:ℝ) * (1/v) := by gcongr; exact inter_subset_right
    _ ≤ _ := by
      have ht : 0 < (v:ℝ) := by linarith
      rw [← mul_div_assoc, mul_one, div_le_iff₀ ht]
      linarith

/-- Let `S` be a finite set with `Steps (insert 1 S)`, and let `T ≥ 1` and `u ≥ 2` be natural
numbers. For every natural `i`, assume `|(insert 1 S) ^ (v^12)| ≥ v^30` where `v = T * u^i`. Let
`f` vanish outside a finite set `C`, with `f 1 = 1` and `f x ≤ 1` everywhere. If
`energy S B f ≤ E` for every finite set `B`, then `1 ≤ 4 * (T^12 + 2 * u^12)^2 * E`. -/
theorem energy_lower (hs : Steps (insert 1 S)) (hT : 1 ≤ T) (hu : 2 ≤ u)
    (hv : ∀ i : ℕ, (T * u ^ i) ^ 30 ≤ #((insert 1 S) ^ ((T * u ^ i) ^ 12)))
    (hc : ∀ x ∉ C, f x = 0) (h1 : f 1 = 1) (hf : ∀ x, f x ≤ 1)
    (he : ∀ B, energy S B f ≤ E) : 1 ≤ 4 * ((T : ℝ) ^ 12 + 2 * (u : ℝ) ^ 12) ^ 2 * E := by
  have hE : 0 ≤ E := (energy_nonneg S ∅ f).trans (he ∅)
  let i := 2*C.card
  obtain ⟨F,p,hp,hm,hcost⟩ := spread hs hT hu hv he i
  have hcard : 2*C.card < (T * u^i)^30 := Nat.lt_two_pow_self.trans_le
    ((scale_lower hT hu i).trans (Nat.le_self_pow (by decide) _))
  have hl := light hc hf hp hcard hm
  rw [h1] at hcost
  have hle : 1 ≤ 2 * ((T:ℝ)^12 + 2 * (u:ℝ)^12) * √E := by
    linarith only [hl,hcost,show 0 ≤ (1/2:ℝ)^i * (u:ℝ)^12 * √E by positivity]
  have h := pow_le_pow_left₀ (by norm_num) hle 2
  rw [mul_pow, Real.sq_sqrt hE] at h
  linarith only [h]

end MathlibExt.GraphTheory.CayleyReturn
