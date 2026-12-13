/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ScalarLinearVariationOfConstants
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Periodic forcing of a scalar linear equation

The one-period return map for a real scalar linear equation is affine with positive slope.
The weighted integral of the forcing decides what happens when that slope is one.
-/

public section

open Function MeasureTheory Set Real
open scoped Topology

namespace MathlibExt.Analysis.ODE

local macro "Sol(" r:term "," g:term "," y:term ")" : term =>
  `(∀ t : ℝ, $y t = $y 0 + ∫ s in (0 : ℝ)..t, $r s * $y s + $g s)
local macro "M(" r:term "," T:term ")" : term => `(Real.exp (∫ s in (0 : ℝ)..$T, $r s))
local macro "J(" r:term "," g:term "," T:term ")" : term =>
  `(∫ s in (0 : ℝ)..$T, Real.exp (-(∫ t in (0 : ℝ)..s, $r t)) * $g s)

variable {r g y : ℝ → ℝ} {T : ℝ}

private lemma shift_solution (hr : LocallyIntegrable r volume) (hg : Continuous g)
    (pr : Periodic r T) (pg : Periodic g T) (hy : Continuous y) (eqn : Sol(r,g,y)) (t : ℝ) :
    y (t + T) = scalarVariationOfConstants r g (y T) t := by
  let k (s : ℝ) := r s * y s + g s
  have hi (a b : ℝ) : IntervalIntegrable k volume a b :=
    (((hr.integrableOn_isCompact isCompact_uIcc).intervalIntegrable.mul_continuousOn
      hy.continuousOn).add (hg.intervalIntegrable _ _))
  have e (t : ℝ) : y (t+T) = y T + ∫ s in (0 : ℝ)..t, r s * y (s+T) + g s := by
    have tr := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := t) k T
    simp only [zero_add] at tr
    have add := intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (t+T))
    have ek : (fun s ↦ k (s+T)) = fun s ↦ r s * y (s+T) + g s :=
      funext fun s ↦ by simp only [k, pr s, pg s]
    rw [ek] at tr
    have e₁ : y (t+T) = y 0 + ∫ s in (0 : ℝ)..t+T, k s := eqn _
    have e₂ : y T = y 0 + ∫ s in (0 : ℝ)..T, k s := eqn _
    linarith
  simpa only [zero_add] using eq_scalarVariationOfConstants (x := fun s ↦ y (s+T)) hr hg
    (hy.comp (continuous_id.add continuous_const)) (fun t ↦ by simpa using e t) t

/-- **A scalar periodic return map determines exactly which solutions repeat.**
Let the real functions $r,g$ have period $T$, with $r$ locally integrable and $g$ continuous.
Suppose $y$ is a continuous solution of $y'=ry+g$ on the real line in integral form from zero.
Put $R(t)=\int_0^t r$, $M=\exp(R(T))$ and $J=\int_0^T e^{-R(s)}g(s)\,ds$.
Then $y$ has period $T$ if and only if $(1-M)y(0)=MJ$.

Source: proved here. -/
theorem periodic_iff_weighted_balance (hr : LocallyIntegrable r volume) (hg : Continuous g)
    (pr : Periodic r T) (pg : Periodic g T) (hy : Continuous y)
    (eqn : ∀ t, y t = y 0 + ∫ s in (0 : ℝ)..t, r s * y s + g s) :
    Periodic y T ↔ (1 - M(r,T)) * y 0 = M(r,T) * J(r,g,T) := by
  have val := eq_scalarVariationOfConstants hr hg hy eqn T
  change y T = M(r,T) * (y 0 + J(r,g,T)) at val
  constructor
  · intro py; have e := py 0; rw [zero_add] at e; linarith
  · intro h; have fix : y T = y 0 := by linarith
    intro t
    rw [shift_solution hr hg pr pg hy eqn, fix, ← eq_scalarVariationOfConstants hr hg hy eqn]

/-- **Periodic scalar solutions have no, one, or all real initial values.**
Let $r,g$ be real $T$-periodic coefficients with $r$ locally integrable and $g$ continuous.
Write $I=\int_0^T r$, $M=e^I$ and $J=\int_0^T\exp(-\int_0^s r)g(s)\,ds$. For the equation
$y'=ry+g$ in integral form on the real line, the initial values $y(0)$ of continuous
$T$-periodic solutions form the singleton $\{MJ/(1-M)\}$ if $I\ne0$. When $I=0$, every
initial value occurs if $J=0$, and none occurs otherwise.

Source: proved here. -/
theorem periodic_initial_values (hr : LocallyIntegrable r volume) (hg : Continuous g)
    (pr : Periodic r T) (pg : Periodic g T) :
    {c : ℝ | ∃ y : ℝ → ℝ, Continuous y ∧ y 0 = c ∧ Periodic y T ∧
      ∀ t, y t = y 0 + ∫ s in (0 : ℝ)..t, r s * y s + g s} =
      if (∫ t in (0 : ℝ)..T, r t) = 0 then (if J(r,g,T) = 0 then univ else ∅)
      else {M(r,T) * J(r,g,T) / (1 - M(r,T))} := by
  ext c
  have E : (∃ y : ℝ → ℝ, Continuous y ∧ y 0 = c ∧ Periodic y T ∧ Sol(r,g,y)) ↔
      (1 - M(r,T))*c = M(r,T)*J(r,g,T) := by
    constructor
    · rintro ⟨y, hy, rfl, hp, eqn⟩; exact (periodic_iff_weighted_balance hr hg pr pg hy eqn).mp hp
    · intro bal; let y := scalarVariationOfConstants r g c
      have h0 : y 0 = c := by simp [y, scalarVariationOfConstants]
      have hy := continuous_scalarVariationOfConstants hr hg c
      have eqn : Sol(r,g,y) := fun t ↦ by
        rw [h0]; exact scalarVariationOfConstants_integral_eq hr hg c t
      refine ⟨y, hy, h0, (periodic_iff_weighted_balance (y := y) hr hg pr pg hy eqn).mpr ?_, eqn⟩
      simpa only [h0] using bal
  rw [mem_ofPred_eq, E]; split_ifs with hI hJ
  · simp [hI, hJ]
  · simp [hI, Ne.symm hJ]
  · have ne : 1 - M(r,T) ≠ 0 := sub_ne_zero.mpr fun h ↦ hI ((Real.exp_eq_one_iff _).mp h.symm)
    rw [mem_singleton_iff, eq_div_iff ne, mul_comm c]

private lemma bounded_return_fixed (z : ℤ → ℝ) {a b : ℝ} (ha : 0 < a)
    (hb : ∃ C, ∀ n, |z n| ≤ C) (step : ∀ n, z (n + 1) = a * z n + b) : z 1 = z 0 := by
  obtain ⟨C, hC⟩ := hb
  let S := range z
  have hu : BddAbove S := ⟨C, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hC n)).2⟩
  have hl : BddBelow S := ⟨-C, by rintro _ ⟨n, rfl⟩; exact (abs_le.mp (hC n)).1⟩
  have U (n) := le_csSup hu (mem_range_self n : z n ∈ S)
  have D (n) := csInf_le hl (mem_range_self n : z n ∈ S)
  let A := (OrderIso.mulLeft₀ a ha).trans (OrderIso.addRight b)
  have inv : A '' S = S := by
    ext x; constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n + 1, step n⟩
    · rintro ⟨n, rfl⟩
      refine ⟨z (n - 1), ⟨n - 1, rfl⟩, ?_⟩
      change a * z (n - 1) + b = z n
      simpa only [sub_add_cancel] using (step (n - 1)).symm
  have top := A.map_csSup' (s := S) (range_nonempty z) hu
  have bot := A.map_csInf' (s := S) (range_nonempty z) hl
  rw [inv] at top bot
  change a * sSup S + b = sSup S at top
  change a * sInf S + b = sInf S at bot
  by_cases e : a = 1
  · subst a; have e₀ := step 0; norm_num at e₀; linarith
  · have eq : (1-a)*(sSup S - sInf S) = 0 := by linarith
    have same := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr (Ne.symm e)))
    linarith [U 0, U 1, D 0, D 1]

/-- **A whole-line solution with periodic scalar coefficients is bounded exactly when periodic.**
Let $T\ne0$, with $T$-periodic real functions $r,g$, where $r$ is locally integrable and $g$
is continuous. For any continuous whole-line solution of $y'=ry+g$ in integral form, the
range of $y$ is bounded precisely when $y$ has period $T$.

Source: proved here. -/
theorem bounded_range_iff_periodic (hT : T ≠ 0) (hr : LocallyIntegrable r volume)
    (hg : Continuous g) (pr : Periodic r T) (pg : Periodic g T) (hy : Continuous y)
    (eqn : ∀ t, y t = y 0 + ∫ s in (0 : ℝ)..t, r s * y s + g s) :
    Bornology.IsBounded (range y) ↔ Periodic y T := by
  refine ⟨fun hb ↦ ?_, fun hp ↦ hp.isBounded_of_continuous hT hy⟩
  let z (n : ℤ) := y (n • T)
  have step (n : ℤ) : z (n+1) = M(r,T)*z n + M(r,T)*J(r,g,T) := by
    have h := shift_solution hr hg (pr.zsmul n) (pg.zsmul n) hy eqn T
    change y (T + n • T) = M(r,T) * (z n + J(r,g,T)) at h
    dsimp [z]; rw [add_zsmul, one_zsmul, add_comm _ T]; linarith
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hb
  have fix := bounded_return_fixed z (Real.exp_pos _) ⟨C, fun n ↦ hC _ (mem_range_self _)⟩ step
  change y ((1 : ℤ) • T) = y ((0 : ℤ) • T) at fix
  rw [one_zsmul, zero_zsmul] at fix
  apply (periodic_iff_weighted_balance hr hg pr pg hy eqn).mpr
  have val := eq_scalarVariationOfConstants hr hg hy eqn T
  change y T = M(r,T) * (y 0 + J(r,g,T)) at val; linarith

end MathlibExt.Analysis.ODE
