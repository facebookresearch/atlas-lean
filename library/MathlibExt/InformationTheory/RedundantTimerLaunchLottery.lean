/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **An optimal hedge against a redundant timer chooses now or never, not a genuine delay.**
A uniform unit-time job has a backup whose duration is either an independent uniform draw or
an exact copy of the original. A scheduler chooses a remaining fraction $u$ between zero and
one and starts the backup at time $1-u$ if the job is still active. The fee per launch is
$c=(1-s^3)/6$ with $0<s<1$. The independent backup saves mean time $u^3/6$ before fees:
it integrates the positive part of the remaining lead over the triangle of duration pairs.
A copied duration saves nothing. Regret is relative to the better delay for each dependence
model. The best deterministic regret is the lesser of the no-launch and equal-regret values.
For any finite delay lottery with positive weights summing to one, sampled independently of
both durations in each model, its worst regret reaches the lower value $c s^3$ exactly when
it launches immediately with probability $s^3$ and
otherwise never launches. No positive probability may be placed on an interior delay.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, considers independent uniform observations.
Proved here: the deterministic and randomized regret frontiers under uncertain timer dependence.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem redundant_timer_launch_lottery (s : ℝ) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    let c := (1-s^3)/6
    let R := fun m k : ℝ => max (c*m) (s^3/6+c*m-k/6)
    (IsLeast {v : ℝ | ∃ u∈Set.Icc (0:ℝ) 1,v=R u (u^3)} (min (s^3/6) (c*s))) ∧
      ∀ (n : ℕ) (w u : Fin n → ℝ), (∀ i,0<w i) → ∑ i,w i=1 →
        (∀ i,u i∈Set.Icc (0:ℝ) 1) → let m := ∑ i,w i*u i; let k := ∑ i,w i*u i^3
        c*s^3≤R m k ∧ (R m k=c*s^3 ↔ m=s^3 ∧ ∀ i,u i=0 ∨ u i=1) := by
  intro c R; obtain ⟨sp,su⟩ := hs
  have sc : 0<s^3 := by positivity
  have s1 : s^3<1 := by simpa using (pow_lt_pow_left₀ su sp.le (by decide : (3:ℕ)≠0))
  have cp : 0<c := by dsimp [c]; linarith
  have c1 : c<1/6 := by dsimp [c]; linarith
  constructor
  · constructor
    · rcases le_total (s^3/6) (c*s) with h|h
      · refine ⟨0,⟨by norm_num,by norm_num⟩,?_⟩; rw [min_eq_left h]; dsimp only [R];
        norm_num [max_eq_right (by positivity : (0:ℝ)≤s^3/6)]
      · refine ⟨s,⟨sp.le,su.le⟩,?_⟩; rw [min_eq_right h]; dsimp only [R]; ring_nf; simp
    · rintro _ ⟨u,hu,rfl⟩; rcases le_total s u with h|h
      · apply le_trans (min_le_right ..)
        exact (mul_le_mul_of_nonneg_left h cp.le).trans (le_max_left ..)
      · have pos := mul_nonneg (mul_nonneg hu.1 (sub_nonneg.mpr h)) (by linarith [hu.1] : 0≤s+u)
        apply le_trans _ (le_max_right ..); by_cases hcs : s^2≤6*c
        · apply le_trans (min_le_left ..); nlinarith only [pos,mul_nonneg hu.1 (sub_nonneg.mpr hcs)]
        · apply le_trans (min_le_right ..); nlinarith only [pos,mul_nonneg (sub_nonneg.mpr h)
            (by linarith : 0≤s^2-6*c)]
  · intro n w u wp _ bound m k
    have cubic i : u i^3≤u i := by
      nlinarith only [mul_nonneg (mul_nonneg (bound i).1 (sub_nonneg.mpr (bound i).2))
        (by linarith [(bound i).1] : 0≤1+u i)]
    have km : k≤m := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cubic i) (wp i).le)
    have lower : c*s^3≤R m k := by
      rcases le_total (s^3) m with h|h
      · exact (mul_le_mul_of_nonneg_left h cp.le).trans (le_max_left ..)
      · apply le_trans _ (le_max_right ..); nlinarith only [km,mul_nonneg (sub_nonneg.mpr h)
          (by linarith : 0≤1/6-c)]
    refine ⟨lower,⟨?_,?_⟩⟩
    · intro eq; have h1 := (le_max_left .. : c*m≤R m k).trans eq.le
      have h2 := (le_max_right .. : s^3/6+c*m-k/6≤R m k).trans eq.le
      have mlim : m≤s^3 := (mul_le_mul_iff_right₀ cp).mp h1
      have close : m=s^3 := by
        by_contra! ne; have lt := lt_of_le_of_ne mlim ne
        nlinarith only [km,h2,mul_pos (sub_pos.mpr lt) (by linarith : 0<1/6-c)]
      have eq' : k=m := by rw [close] at h2 ⊢; linarith only [h2,km,close]
      have indiv := (sum_eq_sum_iff_of_le (s:=univ) (f:=fun i => w i*u i^3) (g:=fun i => w i*u i)
        (fun i _ => mul_le_mul_of_nonneg_left (cubic i) (wp i).le)).mp eq'
      refine ⟨close,fun i => ?_⟩; have h := mul_left_cancel₀ (wp i).ne' (indiv i (mem_univ i))
      have z : u i*(u i-1)*(u i+1)=0 := by linear_combination h
      rcases mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_right (by linarith [(bound i).1])) with v|v
      · exact Or.inl v
      · right; linarith
    · rintro ⟨eq,ends⟩; have ek : k=m := by
        apply sum_congr rfl; intro i _; rcases ends i with h|h <;> simp [h]
      rw [ek,eq]; dsimp only [R]; ring_nf; simp

end InformationTheory
