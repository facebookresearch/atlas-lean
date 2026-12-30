/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Ecology.PlantHerbivoreMaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-!
# Tests for dissipativity and herbivore extinction in plant–herbivore maps

The Beverton–Holt growth map $F(P) = 2P / (1 + P)$ satisfies every hypothesis on the plant growth
map: $F(0) = 0$, it is nondecreasing on $[0, \infty)$, continuous on $(0, \infty)$, and
$F(P) \to 2$. Its fixed points are $0$ and $1$, so its largest fixed point is $K = 1$. With
attack parameter $a = 1/2$, so $a K = 1/2 < 1$, the herbivores die out from $(P_0, H_0) = (1, 1)$,
in both models.

The map $F(P) = P / (1 + P)$ also satisfies every hypothesis, with $F(P) \to 1$, and its only fixed
point is $0$, so $K = 0$. From $(P_0, H_0) = (1, 1)$ with $a = 1/2$ both populations then tend to
$0$ and never exceed $\max\{P_0, H_0\} = 1$, in both models.
-/

namespace DomainsTest.Biology.PlantHerbivoreMaps

open Filter Set
open scoped Topology
open Domains.Biology.Ecology.PlantHerbivoreMaps (plantHerbivore_dissipative_herbivore_extinction)

/-- The Beverton–Holt growth map `2 P / (1 + P)`. -/
private noncomputable def bh (P : ℝ) : ℝ := 2 * P / (1 + P)

/-- The solution from `(1, 1)` with attack parameter `1 / 2`, in Model II if `b` is true and in
Model I otherwise. -/
private noncomputable def traj (b : Bool) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | t + 1 => (bh (traj b t).1 * Real.exp (-(1 / 2 * (traj b t).2)),
      (if b then bh (traj b t).1 else (traj b t).1) * (1 - Real.exp (-(1 / 2 * (traj b t).2))))

private theorem bh_zero : bh 0 = 0 := by simp [bh]

private theorem bh_one : bh 1 = 1 := by norm_num [bh]

private theorem bh_monotoneOn : MonotoneOn bh (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold bh
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem bh_continuousOn : ContinuousOn bh (Ioi 0) := by
  unfold bh
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
    (by linarith [mem_Ioi.mp hx] : (0 : ℝ) < 1 + x).ne'

private theorem bh_tendsto : Tendsto bh atTop (𝓝 2) := by
  have hden : Tendsto (fun P : ℝ => 1 + P) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have h : Tendsto (fun P : ℝ => 2 - 2 / (1 + P)) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with P hP
  have h1 : (1 : ℝ) + P ≠ 0 := (by linarith : (0 : ℝ) < 1 + P).ne'
  unfold bh
  field_simp
  ring

private theorem bh_ne_of_one_lt (P : ℝ) (hP : 1 < P) : bh P ≠ P := by
  unfold bh
  intro h
  have h1 : (0 : ℝ) < 1 + P := by linarith
  rw [div_eq_iff h1.ne'] at h
  nlinarith

/-- From `(1, 1)` with `a = 1 / 2` the herbivores die out, in either model. -/
theorem herbivores_die_out (b : Bool) : Tendsto (fun t => (traj b t).2) atTop (𝓝 0) :=
  ((plantHerbivore_dissipative_herbivore_extinction bh 2 bh_zero bh_monotoneOn bh_continuousOn
    bh_tendsto 1 bh_one bh_ne_of_one_lt (1 / 2) (by norm_num) b (fun t => (traj b t).1)
    (fun t => (traj b t).2) (by norm_num [traj]) (by norm_num [traj]) (fun t => rfl)
    (fun t => rfl)).2.1 (by norm_num)).1

/-- From `(1, 1)` both populations are eventually below `1 + ε`, in either model. -/
theorem eventually_le (b : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, (traj b t).1 ≤ 1 + ε ∧ (traj b t).2 ≤ 1 + ε :=
  (plantHerbivore_dissipative_herbivore_extinction bh 2 bh_zero bh_monotoneOn bh_continuousOn
    bh_tendsto 1 bh_one bh_ne_of_one_lt (1 / 2) (by norm_num) b (fun t => (traj b t).1)
    (fun t => (traj b t).2) (by norm_num [traj]) (by norm_num [traj]) (fun t => rfl)
    (fun t => rfl)).1 ε hε

/-- The growth map `P / (1 + P)`, whose only fixed point is `0`. -/
private noncomputable def sat (P : ℝ) : ℝ := P / (1 + P)

/-- The solution from `(1, 1)` with attack parameter `1 / 2` for the growth map `sat`, in Model II
if `b` is true and in Model I otherwise. -/
private noncomputable def trajSat (b : Bool) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | t + 1 => (sat (trajSat b t).1 * Real.exp (-(1 / 2 * (trajSat b t).2)),
      (if b then sat (trajSat b t).1 else (trajSat b t).1) *
        (1 - Real.exp (-(1 / 2 * (trajSat b t).2))))

private theorem sat_zero : sat 0 = 0 := by simp [sat]

private theorem sat_monotoneOn : MonotoneOn sat (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold sat
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem sat_continuousOn : ContinuousOn sat (Ioi 0) := by
  unfold sat
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
    (by linarith [mem_Ioi.mp hx] : (0 : ℝ) < 1 + x).ne'

private theorem sat_tendsto : Tendsto sat atTop (𝓝 1) := by
  have hden : Tendsto (fun P : ℝ => 1 + P) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_id
  have h : Tendsto (fun P : ℝ => 1 - 1 / (1 + P)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with P hP
  have h1 : (1 : ℝ) + P ≠ 0 := (by linarith : (0 : ℝ) < 1 + P).ne'
  unfold sat
  field_simp
  ring

private theorem sat_ne_of_pos (P : ℝ) (hP : 0 < P) : sat P ≠ P := by
  unfold sat
  intro h
  have h1 : (0 : ℝ) < 1 + P := by linarith
  rw [div_eq_iff h1.ne'] at h
  nlinarith

/-- With no positive fixed point the origin attracts the solution from `(1, 1)`, which never
exceeds `1`, in either model. -/
theorem origin_attracts (b : Bool) :
    Tendsto (fun t => (trajSat b t).1) atTop (𝓝 0) ∧
      Tendsto (fun t => (trajSat b t).2) atTop (𝓝 0) ∧
      ∀ t, max (trajSat b t).1 (trajSat b t).2 ≤ max (trajSat b 0).1 (trajSat b 0).2 :=
  (plantHerbivore_dissipative_herbivore_extinction sat 1 sat_zero sat_monotoneOn sat_continuousOn
    sat_tendsto 0 sat_zero sat_ne_of_pos (1 / 2) (by norm_num) b (fun t => (trajSat b t).1)
    (fun t => (trajSat b t).2) (by norm_num [trajSat]) (by norm_num [trajSat]) (fun t => rfl)
    (fun t => rfl)).2.2 rfl

end DomainsTest.Biology.PlantHerbivoreMaps
