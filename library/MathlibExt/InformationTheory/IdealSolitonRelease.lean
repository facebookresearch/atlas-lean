/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace InformationTheory

open Finset

/-- **Ideal soliton degrees give one expected release in the LT peeling recurrence.**
With $m\ge1$ input packets left, the ideal soliton law assigns probability $1/m$ to degree
one and $1/[d(d-1)]$ to each integer degree $2\le d\le m$. The probabilities sum to one
and the mean degree equals $H_m=\sum_{j=1}^m 1/j$. In the mean-count peeling recurrence a
check of degree $d$ loses a neighbor with probability $d/m$. Starting with $m$ times the
degree law, the expected influx from degree two to degree one is one whenever $m\ge2$.
For every higher degree still possible after this step, the count retained at that degree
plus the influx from the next degree is exactly the ideal count for $m-1$ packets. In the
natural-number indexing below, subtraction denotes $\max\{m-1,0\}$.

Source: D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
University Press (2003). For the specified degree law and mean-count update, normalization,
the harmonic-number formula for the expected degree and the one-release recurrence are proved
here. The statement and proof here are this formalization’s own. -/
public theorem ideal_soliton_release (m : ℕ) (hm : 0 < m) :
    let ρ := fun (n d : ℕ) => if d = 1 then 1 / (n : ℝ) else 1 / (d * ((d : ℝ) - 1))
    let h := fun (n d : ℕ) => n * ρ n d
    (∑ i ∈ range m, ρ m (i + 1)) = 1 ∧
      (∑ i ∈ range m, (i + 1 : ℝ) * ρ m (i + 1)) = (harmonic m : ℝ) ∧
      (2 ≤ m → h m 2 * (2 / m) = 1) ∧
      ∀ d : ℕ, 2 ≤ d → d < m → h (m - 1) d =
        h m d * (1 - d / (m : ℝ)) + h m (d + 1) * ((d + 1 : ℝ) / m) := by
  intro ρ h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have next n j : ρ n (j+1+1) = 1 / ((j+2:ℝ)*(j+1)) := by
    dsimp only [ρ]; rw [ite_eq_right (by omega : j+1+1 ≠ 1)]
    push_cast; ring
  have telescope (n : ℕ) : (∑ j ∈ range n, 1 / ((j+2:ℝ)*(j+1))) = 1-1/(n+1) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
  have norm : (∑ i ∈ range (n+1), ρ (n+1) (i+1)) = 1 := by
    rw [sum_range_succ',show ρ (n+1) 1 = 1/(n+1:ℝ) by simp [ρ]]
    simp_rw [next]
    rw [telescope]
    ring
  have mean : (∑ i ∈ range (n+1), (i+1:ℝ)*ρ (n+1) (i+1)) = (harmonic (n+1):ℝ) := by
    have e j : ((j+1:ℕ)+1:ℝ)*ρ (n+1) (j+1+1) = 1/(j+1:ℝ) := by
      rw [next]
      push_cast
      field_simp
      ring
    rw [sum_range_succ',harmonic_succ]; simp_rw [e]; simp [ρ,harmonic,one_div,Rat.cast_sum]
  refine ⟨norm,mean,?_,?_⟩
  · intro _; dsimp only [h]; norm_num [ρ]; field_simp
  · intro d hd hdm; have d1 : d ≠ 1 := by omega
    have d0 : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
    have d2 : 0 < (d:ℝ)-1 := by linarith [show 2≤(d:ℝ) by exact_mod_cast hd]
    simp only [h,ρ,ite_eq_right d1,show d+1≠1 by omega,ite_false,Nat.succ_sub_one,Nat.cast_succ]
    field_simp [d0.ne',d2.ne']
    ring

end InformationTheory
