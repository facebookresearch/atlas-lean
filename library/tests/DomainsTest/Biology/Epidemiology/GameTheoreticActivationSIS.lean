/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.GameTheoreticActivationSIS
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the SIS epidemic under game-theoretic activation

Witnesses for the results of `Domains.Biology.Epidemiology.GameTheoreticActivationSIS`:

* one class of degree `2` with `β = 1/4`, so `β d = 1/2`, and mass `1`:
  * for `δ = 1/2 ≥ β d`, `0` is the only equilibrium in `[0, 1]` and attracts it;
  * for `δ = 1/4`, `x* = 1/2`; with `L = 2`, the threshold is `θ = 1 > x*` and `x*` is locally
    asymptotically stable; with `L = 4`, `θ = 1/2 = x*`, `x*` still attracts `(0, 1]` but is not
    Lyapunov stable; with `L = 8`, `θ = 1/4 < x*`, the orbit from `1/5` runs `23/100 ≤ θ`,
    `5221/20000 > θ`, `15663/80000 ∈ ((1 - δ) θ, x*)`, and has no limit;
* two classes of degrees `1` and `3`, masses `1/2` and `1/2`, `β = 1/4` and `δ = 2/21`: the
  always-active dynamics has the endemic equilibrium `(5/21, 0)` on the first class, with
  `x̄**(D_1) = 5/42`, and `(2/3, 6/7)` on both, with `x̄**(D_2) = 16/21`, so
  `δ < β ∑_d m_d deg_d = 1/2`; with thresholds `θ_1 = 4 / L` and `θ_2 = 4 / (3 L)`:
  * for `L = 12`, `θ = (1/3, 1/9)`, `d_r = d_1` and `x̄**(D_1) = 5/42 > θ_2`, so the existence
    condition holds, and `(5/21, 0)` is an equilibrium of the closed-loop dynamics;
  * for `L = 8`, `θ = (1/2, 1/6)`, `d_r = d_1` but `x̄**(D_1) = 5/42 < θ_2`, so the condition
    fails and `0` is the only equilibrium in the box;
  * for `L = 1`, `θ = (4, 4/3)`, `d_r = d_2` and `(2/3, 6/7)` is an equilibrium;
  * for `L = 40`, `θ = (1/10, 1/30)` lies below `x̄**` on both `D_1` and `D_2`, so there is no
    class `d_r`, and `0` is the only equilibrium in the box.
-/

open Filter Set
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.GameTheoreticActivationSIS

open Domains.Biology.Epidemiology.GameTheoreticActivationSIS
open Domains.Biology.Epidemiology.GameTheoreticActivationSIS.ActivationParams
open MathlibExt.Dynamics.FixedPointStability

/-! ### One class -/

-- One class of degree `2` and mass `1`, with `β = 1/4`.
private noncomputable def one (δ L : ℝ) : ActivationParams Unit where
  β := 1 / 4
  δ := δ
  L := L
  deg := fun _ => 2
  m := fun _ => 1

/-- For `δ = 1/2 ≥ β d = 1/2`, `0` is the only equilibrium in `[0, 1]`; it is Lyapunov stable and
attracts `[0, 1]`. -/
example : (∀ x ∈ Icc (0 : Unit → ℝ) 1, (one (1 / 2) 1).closedLoopMap x = x ↔ x = 0) ∧
    IsLyapunovStableOn (one (1 / 2) 1).closedLoopMap (Icc 0 1) 0 ∧
    ∀ x ∈ Icc (0 : Unit → ℝ) 1,
      Tendsto (fun k => (one (1 / 2) 1).closedLoopMap^[k] x) atTop (𝓝 0) :=
  (homogeneous_closedLoop (one (1 / 2) 1) (by norm_num [one]) (by norm_num [one])
    (by norm_num [one]) (by norm_num [one]) (by norm_num [one]) (by norm_num [one]) rfl).1
    (by norm_num [one])

private theorem one_xs (L : ℝ) : (one (1 / 4) L).endemicLevel = 1 / 2 := by
  norm_num [one, ActivationParams.endemicLevel]

private theorem one_threshold (L : ℝ) : (one (1 / 4) L).threshold () = 2 / L := by
  norm_num [one, threshold]
  ring

/-- For `δ = 1/4` and `L = 2`, `x* = 1/2` lies below the threshold `θ = 1`: the equilibria in the
box are `0` and `x*`, which attracts `(0, 1]` and is locally asymptotically stable. -/
example : (∀ x ∈ Icc (0 : Unit → ℝ) 1,
      (one (1 / 4) 2).closedLoopMap x = x ↔ x = 0 ∨ x = fun _ => 1 / 2) ∧
    IsLocallyAsymptoticallyStableOn (one (1 / 4) 2).closedLoopMap (Icc 0 1) fun _ => 1 / 2 := by
  have h := (homogeneous_closedLoop (one (1 / 4) 2) (by norm_num [one]) (by norm_num [one])
    (by norm_num [one]) (by norm_num [one]) (by norm_num [one]) (by norm_num [one]) rfl).2.1
    (by norm_num [one])
    (by rw [one_xs, one_threshold]; norm_num)
  rw [one_xs] at h
  exact ⟨h.1, h.2.2.1 (by rw [one_threshold]; norm_num)⟩

/-- For `δ = 1/4` and `L = 4`, `x* = 1/2` equals the threshold: it attracts `(0, 1]` but is not
Lyapunov stable, as a state just above `1/2` drops to about `3/8` in one step. -/
example : (∀ x ∈ Icc (0 : Unit → ℝ) 1, 0 < x () →
      Tendsto (fun k => (one (1 / 4) 4).closedLoopMap^[k] x) atTop (𝓝 fun _ => 1 / 2)) ∧
    ¬ IsLyapunovStableOn (one (1 / 4) 4).closedLoopMap (Icc 0 1) fun _ => 1 / 2 := by
  have h := (homogeneous_closedLoop (one (1 / 4) 4) (by norm_num [one]) (by norm_num [one])
    (by norm_num [one]) (by norm_num [one]) (by norm_num [one]) (by norm_num [one]) rfl).2.1
    (by norm_num [one])
    (by rw [one_xs, one_threshold]; norm_num)
  rw [one_xs] at h
  exact ⟨h.2.1, h.2.2.2 (by rw [one_threshold]; norm_num)⟩

/-- For `δ = 1/4` and `L = 8`, the threshold `θ = 1/4` lies below `x* = 1/2`: the orbit from `1/5`
moves up to `23/100 ≤ θ`, then to `5221/20000 > θ`, then down to `15663/80000`, inside
`((1 - δ) θ, x*) = (3/16, 1/2)`. -/
example : (one (1 / 4) 8).closedLoopMap^[1] (fun _ => 1 / 5) () = 23 / 100 ∧
    (one (1 / 4) 8).closedLoopMap^[2] (fun _ => 1 / 5) () = 5221 / 20000 ∧
    (one (1 / 4) 8).closedLoopMap^[3] (fun _ => 1 / 5) () = 15663 / 80000 := by
  have h1 : (one (1 / 4) 8).closedLoopMap (fun _ => 1 / 5) = fun _ => 23 / 100 := by
    funext u
    norm_num [closedLoopMap, prevalence, threshold, one]
  have h2 : (one (1 / 4) 8).closedLoopMap (fun _ => 23 / 100) = fun _ => 5221 / 20000 := by
    funext u
    norm_num [closedLoopMap, prevalence, threshold, one]
  have h3 : (one (1 / 4) 8).closedLoopMap (fun _ => 5221 / 20000) = fun _ => 15663 / 80000 := by
    funext u
    norm_num [closedLoopMap, prevalence, threshold, one]
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3]
  norm_num

/-- For `δ = 1/4` and `L = 8`, `0` is the only equilibrium in the box, and the orbit from `1/5`
crosses the threshold `θ = 1/4` infinitely often, eventually stays in `(3/16, 1/2)`, and does not
converge. -/
example : (∀ x ∈ Icc (0 : Unit → ℝ) 1, (one (1 / 4) 8).closedLoopMap x = x ↔ x = 0) ∧
    (∀ N, ∃ k ≥ N, (one (1 / 4) 8).closedLoopMap^[k] (fun _ => 1 / 5) () ≤ 1 / 4) ∧
    (∀ N, ∃ k ≥ N, 1 / 4 < (one (1 / 4) 8).closedLoopMap^[k] (fun _ => 1 / 5) ()) ∧
    (∀ᶠ k in atTop, 3 / 16 < (one (1 / 4) 8).closedLoopMap^[k] (fun _ => 1 / 5) () ∧
      (one (1 / 4) 8).closedLoopMap^[k] (fun _ => 1 / 5) () < 1 / 2) ∧
    ¬ ∃ ℓ, Tendsto (fun k => (one (1 / 4) 8).closedLoopMap^[k] (fun _ => 1 / 5)) atTop (𝓝 ℓ) := by
  have h := (homogeneous_closedLoop (one (1 / 4) 8) (by norm_num [one]) (by norm_num [one])
    (by norm_num [one]) (by norm_num [one]) (by norm_num [one]) (by norm_num [one]) rfl).2.2
    (by norm_num [one])
    (by rw [one_xs, one_threshold]; norm_num)
  have hx : (fun _ => (1 : ℝ) / 5) ∈ Icc (0 : Unit → ℝ) 1 :=
    ⟨fun _ => by norm_num, fun _ => by norm_num⟩
  obtain ⟨-, hle, hgt, hband, hlim⟩ := h.2 _ hx (by norm_num)
  have hθ : (one (1 / 4) 8).threshold () = 1 / 4 := by rw [one_threshold]; norm_num
  have hδ : (1 - (one (1 / 4) 8).δ) * (1 / 4) = 3 / 16 := by norm_num [one]
  rw [hθ] at hle hgt hband
  rw [one_xs, hδ] at hband
  exact ⟨h.1, hle, hgt, hband, hlim⟩

/-! ### Two classes -/

-- Two classes of degrees `1` and `3`, masses `1/2` and `1/2`, with `β = 1/4` and `δ = 2/21`.
private noncomputable def two (L : ℝ) : ActivationParams (Fin 2) where
  β := 1 / 4
  δ := 2 / 21
  L := L
  deg := ![1, 3]
  m := ![1 / 2, 1 / 2]

private theorem two_deg_pos (L : ℝ) : ∀ d, 0 < (two L).deg d := by
  intro d
  fin_cases d <;> norm_num [two]

private theorem two_m_pos (L : ℝ) : ∀ d, 0 < (two L).m d := by
  intro d
  fin_cases d <;> norm_num [two]

private theorem two_mono (L : ℝ) : StrictMono (two L).deg := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [two]

private theorem two_end (L : ℝ) :
    (two L).δ < (two L).β * ∑ d, (two L).m d * (two L).deg d := by
  norm_num [two, Fin.sum_univ_two]

private theorem mem_classesUpTo_fin {j d : Fin 2} : d ∈ classesUpTo j ↔ d ≤ j := by
  simp [classesUpTo]

private theorem two_ep (L : ℝ) (j : Fin 2) (x : Fin 2 → ℝ) (hx : x ∈ Icc (0 : Fin 2 → ℝ) 1)
    (hx0 : x ≠ 0) (hfix : (two L).alwaysActiveMap (classesUpTo j) x = x) :
    (two L).endemicPrevalence (classesUpTo j) = ∑ t ∈ classesUpTo j, (two L).m t * x t :=
  ((alwaysActive_equilibria (two L) (by norm_num [two]) (by norm_num [two]) (two_deg_pos L)
    (two_m_pos L) _).2.2 x hx hx0 hfix).2.2.symm

private theorem two_ep0 (L : ℝ) : (two L).endemicPrevalence (classesUpTo 0) = 5 / 42 := by
  have hfix : (two L).alwaysActiveMap (classesUpTo 0) ![5 / 21, 0] = ![5 / 21, 0] := by
    funext d
    fin_cases d <;>
      norm_num [alwaysActiveMap, two, mem_classesUpTo_fin, Finset.sum_filter, classesUpTo,
        Fin.sum_univ_two]
  rw [two_ep L 0 _ ⟨fun d => by fin_cases d <;> norm_num, fun d => by fin_cases d <;> norm_num⟩
    (fun h => by have := congrFun h 0; norm_num at this) hfix]
  norm_num [two, classesUpTo, Finset.sum_filter, Fin.sum_univ_two]

private theorem two_ep1 (L : ℝ) : (two L).endemicPrevalence (classesUpTo 1) = 16 / 21 := by
  have hfix : (two L).alwaysActiveMap (classesUpTo 1) ![2 / 3, 6 / 7] = ![2 / 3, 6 / 7] := by
    funext d
    fin_cases d <;>
      norm_num [alwaysActiveMap, two, mem_classesUpTo_fin, Finset.sum_filter, classesUpTo,
        Fin.sum_univ_two]
  rw [two_ep L 1 _ ⟨fun d => by fin_cases d <;> norm_num, fun d => by fin_cases d <;> norm_num⟩
    (fun h => by have := congrFun h 0; norm_num at this) hfix]
  norm_num [two, classesUpTo, Finset.sum_filter, Fin.sum_univ_two]

private theorem two_threshold (L : ℝ) :
    (two L).threshold 0 = 4 / L ∧ (two L).threshold 1 = 4 / (3 * L) := by
  constructor <;> norm_num [two, threshold] <;> ring

private theorem two_iff {L : ℝ} (hL : 0 < L)
    (hr : (two L).endemicPrevalence (classesUpTo 0) ≤ (two L).threshold 0)
    (hmax : ∀ j, (0 : Fin 2) < j →
      (two L).threshold j < (two L).endemicPrevalence (classesUpTo j)) :
    (∃ x ∈ Icc (0 : Fin 2 → ℝ) 1, x ≠ 0 ∧ (two L).closedLoopMap x = x) ↔
      (∀ j, j ≤ (0 : Fin 2)) ∨
        ∀ j, (0 : Fin 2) < j → (two L).threshold j < (two L).endemicPrevalence (classesUpTo 0) :=
  (closedLoop_endemic_iff (two L) (by norm_num [two]) (by norm_num [two]) hL (two_deg_pos L)
    (two_mono L) (two_m_pos L) (two_end L) hr hmax).1

private theorem fin2_gt_zero {j : Fin 2} (hj : (0 : Fin 2) < j) : j = 1 := by
  fin_cases j
  · exact absurd hj (lt_irrefl _)
  · rfl

/-- For `L = 12`, the thresholds are `1/3` and `1/9`: `d_r = d_1`, as `x̄**(D_1) = 5/42 ≤ 1/3` and
`x̄**(D_2) = 16/21 > 1/9`; and `x̄**(D_1) > 1/9`, so the closed-loop dynamics has an equilibrium
other than `0` in the box, which is `(5/21, 0)`. -/
example : (∃ x ∈ Icc (0 : Fin 2 → ℝ) 1, x ≠ 0 ∧ (two 12).closedLoopMap x = x) ∧
    (two 12).closedLoopMap ![5 / 21, 0] = ![5 / 21, 0] := by
  obtain ⟨h0, h1⟩ := two_threshold 12
  refine ⟨(two_iff (by norm_num) (by rw [two_ep0, h0]; norm_num) fun j hj => ?_).2
    (Or.inr fun j hj => ?_), ?_⟩
  · rw [fin2_gt_zero hj, two_ep1, h1]
    norm_num
  · rw [fin2_gt_zero hj, two_ep0, h1]
    norm_num
  · funext d
    fin_cases d <;> norm_num [closedLoopMap, prevalence, threshold, two, Fin.sum_univ_two]

/-- For `L = 8`, the thresholds are `1/2` and `1/6`: `d_r = d_1` again, but
`x̄**(D_1) = 5/42 < 1/6`, so `0` is the only equilibrium of the closed-loop dynamics in the box. -/
example : ¬ ∃ x ∈ Icc (0 : Fin 2 → ℝ) 1, x ≠ 0 ∧ (two 8).closedLoopMap x = x := by
  obtain ⟨h0, h1⟩ := two_threshold 8
  rw [two_iff (by norm_num) (by rw [two_ep0, h0]; norm_num) fun j hj => by
    rw [fin2_gt_zero hj, two_ep1, h1]; norm_num]
  rintro (hlast | hc)
  · exact absurd (hlast 1) (by decide)
  · have := hc 1 (by decide)
    rw [two_ep0, h1] at this
    norm_num at this

/-- For `L = 1`, the thresholds are `4` and `4/3`: `d_r = d_2`, as `x̄**(D_2) = 16/21 ≤ 4/3`, and
`(2/3, 6/7)` is an equilibrium of the closed-loop dynamics. -/
example : (∃ x ∈ Icc (0 : Fin 2 → ℝ) 1, x ≠ 0 ∧ (two 1).closedLoopMap x = x) ∧
    (two 1).closedLoopMap ![2 / 3, 6 / 7] = ![2 / 3, 6 / 7] := by
  obtain ⟨h0, h1⟩ := two_threshold 1
  have hr1 : (two 1).endemicPrevalence (classesUpTo 1) ≤ (two 1).threshold 1 := by
    rw [two_ep1, h1]
    norm_num
  refine ⟨(closedLoop_endemic_iff (two 1) (by norm_num [two]) (by norm_num [two]) one_pos
    (two_deg_pos 1) (two_mono 1) (two_m_pos 1) (two_end 1) hr1 fun j hj => ?_).1.2
    (Or.inl fun j => ?_), ?_⟩
  · exact absurd hj (by revert j; exact Fin.forall_fin_two.2 ⟨by decide, by decide⟩)
  · revert j
    exact Fin.forall_fin_two.2 ⟨by decide, by decide⟩
  · funext d
    fin_cases d <;> norm_num [closedLoopMap, prevalence, threshold, two, Fin.sum_univ_two]

/-- For `L = 40`, the thresholds `1/10` and `1/30` lie below `x̄**(D_1) = 5/42` and
`x̄**(D_2) = 16/21`, so there is no class `d_r`, and `0` is the only equilibrium of the
closed-loop dynamics in the box. -/
example : ∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, (two 40).closedLoopMap x = x → x = 0 := by
  obtain ⟨h0, h1⟩ := two_threshold 40
  refine closedLoop_eq_zero_of_forall_lt (two 40) (by norm_num [two]) (by norm_num [two])
    (by norm_num [two]) (two_deg_pos 40) (two_mono 40) (two_m_pos 40)
    (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · rw [two_ep0, h0]
    norm_num
  · rw [two_ep1, h1]
    norm_num

end DomainsTest.Biology.Epidemiology.GameTheoreticActivationSIS
