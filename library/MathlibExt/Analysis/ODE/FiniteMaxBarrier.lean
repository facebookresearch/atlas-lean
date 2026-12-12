/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Basic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Lattice

/-!
# Barriers for a finite maximum of differentiable functions

The maximum `M(s) = max_i g i s` of finitely many differentiable functions need not be
differentiable, but its right slopes at `x` are eventually below any `r` that exceeds the
derivatives of the functions attaining the maximum at `x` (`eventually_slope_sup'_lt`). With the
comparison principle for right Dini derivatives
(`image_le_of_liminf_slope_right_lt_deriv_boundary'`), this gives an exponential barrier for `M`
(`sup'_le_barrier`): if the active functions decay towards `L` at the rate `κ` while `M` lies in
`[L + ε, L + ε + C]`, then `M(x) ≤ L + ε + C e^{-κ (x - a)}`.

## Main results

* `eventually_slope_sup'_lt`: the right slopes of a finite maximum are eventually bounded by the
  derivatives of the active functions.
* `sup'_le_barrier`: an exponential barrier for a finite maximum.
-/

@[expose] public section

open Filter Set Real
open scoped Topology

namespace MathlibExt.Analysis.ODE

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Right slopes of a finite maximum.** Let $\iota$ be a nonempty finite type and let each
$g_i : \mathbb{R} \to \mathbb{R}$ have the derivative $d_i$ at $x$. If $d_i < r$ for every $i$ with
$g_i(x) = \max_j g_j(x)$, then for $z > x$ close to $x$ the slope of $s \mapsto \max_j g_j(s)$
between $x$ and $z$ is below $r$.

Source: derived here. -/
theorem eventually_slope_sup'_lt {g : ι → ℝ → ℝ} {d : ι → ℝ} {x r : ℝ}
    (hg : ∀ i, HasDerivAt (g i) (d i) x)
    (hr : ∀ i, g i x = Finset.univ.sup' Finset.univ_nonempty (fun j => g j x) → d i < r) :
    ∀ᶠ z in 𝓝[>] x,
      slope (fun s => Finset.univ.sup' Finset.univ_nonempty (fun j => g j s)) x z < r := by
  set M := Finset.univ.sup' Finset.univ_nonempty (fun j => g j x) with hM
  have key : ∀ i, ∀ᶠ z in 𝓝[>] x, g i z < M + r * (z - x) := by
    intro i
    by_cases hi : g i x = M
    · have hs : Tendsto (slope (g i) x) (𝓝[>] x) (𝓝 (d i)) :=
        (hasDerivAt_iff_tendsto_slope.1 (hg i)).mono_left
          (nhdsWithin_mono _ fun z hz => ne_of_gt (mem_Ioi.1 hz))
      filter_upwards [hs.eventually (gt_mem_nhds (hr i hi)), self_mem_nhdsWithin]
        with z hz (hzx : x < z)
      rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hzx)] at hz
      linarith
    · have hlt : g i x < M :=
        lt_of_le_of_ne (Finset.le_sup' (fun j => g j x) (Finset.mem_univ i)) hi
      have hc : Tendsto (fun z => M + r * (z - x) - g i z) (𝓝[>] x) (𝓝 (M - g i x)) := by
        have h1 : Tendsto (fun z => M + r * (z - x)) (𝓝[>] x) (𝓝 M) := by
          have : Tendsto (fun z => M + r * (z - x)) (𝓝 x) (𝓝 (M + r * (x - x))) :=
            (continuous_const.add
              (continuous_const.mul (continuous_id.sub continuous_const))).tendsto x
          rw [sub_self, mul_zero, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact h1.sub ((hg i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      filter_upwards [hc.eventually (lt_mem_nhds (sub_pos.2 hlt))] with z hz
      linarith
  filter_upwards [eventually_all.2 key, self_mem_nhdsWithin] with z hz (hzx : x < z)
  rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hzx)]
  have : Finset.univ.sup' Finset.univ_nonempty (fun j => g j z) < M + r * (z - x) :=
    (Finset.sup'_lt_iff _).2 fun j _ => hz j
  linarith

/-- **Exponential barrier for a finite maximum.** Let $\iota$ be a nonempty finite type, let each
$g_i : \mathbb{R} \to \mathbb{R}$ have the derivative $g'_i(x)$ at every $x \ge a$, and let
$\kappa > 0$, $\varepsilon > 0$, $C \ge 0$ with $\max_j g_j(a) \le L + \varepsilon + C$. If
$g'_i(x) \le -\kappa (g_i(x) - L)$ whenever $x \ge a$ and $g_i(x) = \max_j g_j(x)$ lies in
$[L + \varepsilon, L + \varepsilon + C]$, then
$\max_j g_j(x) \le L + \varepsilon + C e^{-\kappa (x - a)}$ for every $x \ge a$.

Source: derived here. -/
theorem sup'_le_barrier {g g' : ι → ℝ → ℝ} {a L κ ε C : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hC : 0 ≤ C) (hg : ∀ i x, a ≤ x → HasDerivAt (g i) (g' i x) x)
    (h0 : Finset.univ.sup' Finset.univ_nonempty (fun j => g j a) ≤ L + ε + C)
    (hd : ∀ x, a ≤ x → ∀ i, g i x = Finset.univ.sup' Finset.univ_nonempty (fun j => g j x) →
      L + ε ≤ g i x → g i x ≤ L + ε + C → g' i x ≤ -κ * (g i x - L)) {x : ℝ} (hx : a ≤ x) :
    Finset.univ.sup' Finset.univ_nonempty (fun j => g j x) ≤ L + ε + C * exp (-κ * (x - a)) := by
  set M : ℝ → ℝ := fun s => Finset.univ.sup' Finset.univ_nonempty (fun j => g j s) with hMdef
  set B : ℝ → ℝ := fun s => L + ε + C * exp (-κ * (s - a)) with hBdef
  set B' : ℝ → ℝ := fun s => C * (exp (-κ * (s - a)) * (-κ)) with hB'def
  set act : ℝ → Finset ι := fun s => Finset.univ.filter (fun i => g i s = M s) with hact
  have hactne : ∀ s, (act s).Nonempty := fun s => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j => g j s)
    exact ⟨i, by simp [act, M, hi]⟩
  set F' : ℝ → ℝ := fun s => (act s).sup' (hactne s) (fun i => g' i s) with hF'
  have hBd : ∀ s, HasDerivAt B (B' s) s := fun s => by
    have h1 := (((hasDerivAt_id s).sub_const a).const_mul (-κ)).exp
    simp only [mul_one] at h1
    exact (h1.const_mul C).const_add (L + ε)
  have hcomp := image_le_of_liminf_slope_right_lt_deriv_boundary' (f := M) (f' := F')
    (a := a) (b := x) ?_ ?_ (B := B) (B' := B') ?_ ?_ ?_ ?_ (right_mem_Icc.2 hx)
  · exact hcomp
  · exact ContinuousOn.finset_sup'_apply Finset.univ_nonempty fun i _ s hs =>
      (hg i s hs.1).continuousAt.continuousWithinAt
  · intro s hs r hr
    refine (eventually_slope_sup'_lt (fun i => hg i s hs.1) fun i hi => ?_).frequently
    have hmem : i ∈ act s := by simp [act, M, hi]
    exact lt_of_le_of_lt (Finset.le_sup' (fun i => g' i s) hmem) hr
  · simp only [B, sub_self, mul_zero, exp_zero, mul_one]
    exact h0
  · exact fun s _ => (hBd s).continuousAt.continuousWithinAt
  · exact fun s _ => (hBd s).hasDerivWithinAt
  · intro s hs hMB
    rw [Finset.sup'_lt_iff]
    intro i hi
    have hiM : g i s = M s := (Finset.mem_filter.1 hi).2
    have hexp : exp (-κ * (s - a)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [hs.1])
    have hexp0 := exp_pos (-κ * (s - a))
    have h1 : L + ε ≤ g i s := by
      rw [hiM, hMB]; simp only [B]; nlinarith
    have h2 : g i s ≤ L + ε + C := by
      rw [hiM, hMB]; simp only [B]; nlinarith
    have hgi := hd s hs.1 i hiM h1 h2
    have hval : B' s = -κ * (g i s - L - ε) := by
      rw [hiM, hMB]; simp only [B, B']; ring
    rw [hval]
    nlinarith

end MathlibExt.Analysis.ODE
