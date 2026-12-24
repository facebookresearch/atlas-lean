/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Domains.Biology.Epidemiology.SIRAsymptotics
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Fast predation in the Bazykin–Berezovskaya model

The fast system conserves `firstIntegral` for positive initial prey. Nonnegative solutions
approach the prey axis. For positive initial populations, `IsSolution.fastCollapse` gives the
limiting prey interval and the sharp predator threshold for reaching or falling below the
Allee level in the limit. `IsEntryExitPair` records the separate slow passage equation only.

## References

* [J. Borsotti and M. Sensi, *A geometric analysis of the Bazykin-Berezovskaya predator-prey
  model with Allee effect in an economic framework* (Propositions 1–3 and §3)][borsottiSensi2026]
  (not read; unverified). The statements here follow the ATLAS roadmap.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace Domains.Biology.PopulationDynamics.BazykinBerezovskaya

/-- **Bazykin–Berezovskaya trajectories.** The prey $u$ and predator $v$ have derivatives
$-uv+εu(u-ℓ)(1-u)$ and $-γv(m-u)$ at every real time $t≥0$, respectively. The biological
range is $0≤u≤1$, $v≥0$, $0<ℓ<1$, $m,γ>0$ and $ε≥0$, with $ε=0$ for the fast system.
The equations alone impose no range restrictions. -/
def IsSolution (ℓ m γ ε : ℝ) (u v : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt u (-(u t * v t) + ε * u t * (u t - ℓ) * (1 - u t)) t ∧
    HasDerivAt v (-γ * v t * (m - u t)) t

/-- **Fast predation first integral.** At prey density $u>0$ and predator density $v$,
with break-even level $m$ and conversion ratio $γ>0$, put $Γ(u,v)=m\log u-u-v/γ$.
The formula is total on the reals with $\log 0=0$, $\log(-u)=\log u$ and division by zero
returning zero. -/
noncomputable def firstIntegral (m γ u v : ℝ) : ℝ := m * log u - u - v / γ

/-- **Fast collapse curve.** For positive prey $u$, Allee level $ℓ$, break-even level $m$
and conversion ratio $γ$, the predator threshold is $α(u)=γ(m\log(u/ℓ)-u+ℓ)$.
Outside this range the same expression uses $\log 0=0$, $\log(-x)=\log x$ and division
by zero returning zero. -/
noncomputable def collapseThreshold (ℓ m γ u : ℝ) : ℝ := γ * (m * log (u / ℓ) - u + ℓ)

/-- **Leading-order entry–exit relation.** For $0<ℓ<m<1$, entry prey $a∈(ℓ,m)$ and exit
prey $b∈(m,1)$ satisfy the logarithmic balance

$$
ℓ(1-m)\log\frac{1-b}{1-a}+m(ℓ-1)\log\frac{b}{a}+(m-ℓ)\log\frac{b-ℓ}{a-ℓ}=0.
$$

The predicate includes all these strict inequalities. -/
def IsEntryExitPair (ℓ m a b : ℝ) : Prop :=
  0 < ℓ ∧ a ∈ Ioo ℓ m ∧ b ∈ Ioo m 1 ∧
    ℓ * (1 - m) * log ((1 - b) / (1 - a)) + m * (ℓ - 1) * log (b / a) +
      (m - ℓ) * log ((b - ℓ) / (a - ℓ)) = 0

variable {ℓ m γ : ℝ} {u v : ℝ → ℝ}

-- Use the SIR equations with unit denominator, infection coefficient γ and removal rate γm.
private theorem IsSolution.toSIR (h : IsSolution ℓ m γ 0 u v) (hγ : 0 < γ) :
    MathlibExt.Biology.Epidemiology.SIR.IsSolution γ (γ * m) 1 u (fun t => v t / γ)
      (fun t => u 0 + v 0 / γ - (u t + v t / γ)) := by
  constructor <;> intro t ht
  · apply (h t ht).1.congr_deriv
    field_simp
    ring
  · apply ((h t ht).2.div_const γ).congr_deriv
    field_simp
    ring
  · apply (((h t ht).1.add ((h t ht).2.div_const γ)).const_sub _).congr_deriv
    field_simp
    ring

/-- **Conservation during fast predation.** For real $ℓ,m$, $γ>0$ and $u(0)>0$, any
solution of the fast equations ($ε=0$) has $Γ(u(t),v(t))=Γ(u(0),v(0))$ for all $t≥0$.
No positivity of the predator is required. -/
theorem IsSolution.firstIntegral_eq (h : IsSolution ℓ m γ 0 u v) (hγ : 0 < γ)
    (hu : 0 < u 0) {t : ℝ} (ht : 0 ≤ t) :
    firstIntegral m γ (u t) (v t) = firstIntegral m γ (u 0) (v 0) := by
  have hd (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun r => firstIntegral m γ (u r) (v r)) 0 s := by
    have hp := ((h.toSIR hγ).susceptible_pos_iff hs).2 hu
    obtain ⟨du, dv⟩ := h s hs
    apply ((((du.log hp.ne').const_mul m).sub du).sub (dv.div_const γ)).congr_deriv
    field_simp
    ring
  exact constant_of_has_deriv_right_zero (b := t)
    (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    (fun s hs => (hd s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩

/-- **Fast approach to the prey axis.** For real $ℓ$, positive $m,γ$ and nonnegative
initial populations, any solution with $ε=0$ has $v(t)→0$ and $u(t)→x∈[0,u(0)]$ as
$t→∞$. The limiting prey level satisfies $x=u(0)\exp(-(u(0)+v(0)/γ-x)/m)$. -/
theorem IsSolution.tendsto_preyAxis (h : IsSolution ℓ m γ 0 u v) (hm : 0 < m)
    (hγ : 0 < γ) (hu : 0 ≤ u 0) (hv : 0 ≤ v 0) :
    ∃ x ∈ Icc 0 (u 0), Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 0) ∧
      x = u 0 * exp (-(u 0 + v 0 / γ - x) / m) := by
  obtain ⟨x, _, hx, hi, _, hx₀, hxu, _, he⟩ :=
    (h.toSIR hγ).tendsto_final_size hγ.le (mul_pos hγ hm) zero_le_one hu
      (div_nonneg hv hγ.le) (sub_self _).ge
  refine ⟨x, ⟨hx₀, hxu⟩, hx, ?_, ?_⟩
  · simpa [div_mul_cancel₀ _ hγ.ne'] using hi.mul_const γ
  · convert he using 2
    congr 1
    field_simp

private theorem axis_monotonicity (hm : 0 < m) :
    StrictMonoOn (fun x => firstIntegral m γ x 0) (Ioc 0 m) ∧
    StrictAntiOn (fun x => firstIntegral m γ x 0) (Ici m) := by
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt (fun y => firstIntegral m γ y 0) (m * x⁻¹ - 1) x := by
    exact ((((Real.hasDerivAt_log hx.ne').const_mul m).sub (hasDerivAt_id' x)).sub_const _)
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hd x hx.1).deriv, ← div_eq_mul_inv, sub_pos, one_lt_div hx.1]
    exact hx.2
  · refine strictAntiOn_of_deriv_neg (convex_Ici _)
      (fun x hx => (hd x (hm.trans_le hx)).continuousAt.continuousWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    have hx' := hm.trans (mem_Ioi.mp hx)
    rw [(hd x hx').deriv, ← div_eq_mul_inv, sub_neg, div_lt_one hx']
    exact hx

/-- **Level curve through the Allee point.** For $ℓ,u,γ>0$ and real $m,v$, the difference
$α(u)-v$ is $γ$ times the difference $Γ(u,v)-Γ(ℓ,0)$. -/
theorem collapseThreshold_sub {x y : ℝ} (hℓ : 0 < ℓ) (hγ : 0 < γ) (hx : 0 < x) :
    collapseThreshold ℓ m γ x - y = γ * (firstIntegral m γ x y - firstIntegral m γ ℓ 0) := by
  unfold collapseThreshold firstIntegral
  rw [log_div hx.ne' hℓ.ne']
  field_simp
  ring

/-- **Fast limit for positive initial data.** For real $ℓ$, positive $m,γ$ and strictly
positive initial prey and predator densities, a solution with $ε=0$ approaches $(x,0)$
with $0<x<\min(m,u(0))$ and $Γ(x,0)=Γ(u(0),v(0))$. -/
theorem IsSolution.fastLimit (h : IsSolution ℓ m γ 0 u v) (hm : 0 < m)
    (hγ : 0 < γ) (hu : 0 < u 0) (hv : 0 < v 0) :
    ∃ x ∈ Ioo 0 (min m (u 0)), Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 0) ∧
      firstIntegral m γ x 0 = firstIntegral m γ (u 0) (v 0) := by
  obtain ⟨x, hxu, hx, hy, he⟩ := h.tendsto_preyAxis hm hγ hu.le hv.le
  have hp : 0 < x := he.symm ▸ mul_pos hu (exp_pos _)
  have hlim : Tendsto (fun t => firstIntegral m γ (u t) (v t)) atTop
      (𝓝 (firstIntegral m γ x 0)) :=
    (((hx.log hp.ne').const_mul m).sub hx).sub (hy.div_const γ)
  have heq := tendsto_nhds_unique hlim (tendsto_const_nhds.congr'
    (eventually_atTop.2 ⟨0, fun t ht => (h.firstIntegral_eq hγ hu ht).symm⟩))
  have hlt : firstIntegral m γ x 0 < firstIntegral m γ (u 0) 0 := by
    rw [heq]
    simpa [firstIntegral] using sub_lt_self (m * log (u 0) - u 0) (div_pos hv hγ)
  have hdec := (axis_monotonicity (γ := γ) hm).2
  have hxm : x < m := by
    by_contra! hm₁
    exact hlt.not_ge (hdec.antitoneOn hm₁ (hm₁.trans hxu.2) hxu.2)
  have hxu' := hxu.2.lt_of_ne (fun e => hlt.ne (by rw [e]))
  exact ⟨x, ⟨hp, lt_min hxm hxu'⟩, hx, hy, heq⟩

/-- **Fast collapse criterion.** For $0<ℓ<m$, $γ>0$ and strictly positive initial prey
and predator densities, a solution with $ε=0$ approaches $(x,0)$ with $0<x<\min(m,u(0))$.
The limit is at or below $ℓ$ exactly when $v(0)≥α(u(0))$. This holds for every positive
initial predator density, with no lower bound on its distance from zero. -/
theorem IsSolution.fastCollapse (h : IsSolution ℓ m γ 0 u v) (hℓ : 0 < ℓ) (hℓm : ℓ < m)
    (hγ : 0 < γ) (hu : 0 < u 0) (hv : 0 < v 0) :
    ∃ x ∈ Ioo 0 (min m (u 0)), Tendsto u atTop (𝓝 x) ∧ Tendsto v atTop (𝓝 0) ∧
      (x ≤ ℓ ↔ collapseThreshold ℓ m γ (u 0) ≤ v 0) := by
  have hm := hℓ.trans hℓm
  obtain ⟨x, hx, hu', hv', heq⟩ := h.fastLimit hm hγ hu hv
  refine ⟨x, hx, hu', hv', ?_⟩
  have hinc := (axis_monotonicity (γ := γ) hm).1
  conv_rhs =>
    rw [← sub_nonpos, collapseThreshold_sub hℓ hγ hu, ← heq, ← not_lt,
      mul_pos_iff_of_pos_left hγ, not_lt, sub_nonpos]
  exact (hinc.le_iff_le ⟨hx.1, hx.2.le.trans (min_le_left _ _)⟩ ⟨hℓ, hℓm.le⟩).symm

/-- **Sign of the fast collapse curve.** Suppose $0<ℓ<1$, $ℓ<m$ and $γ>0$. Among prey
levels $0<u≤1$, if $m<(ℓ-1)/\log ℓ$ then $α$ is positive precisely on $(ℓ,r)$, where
$r$ is its unique zero in $(m,1)$. If $m>(ℓ-1)/\log ℓ$ then $α$ is positive precisely
for $u>ℓ$. -/
theorem collapseThreshold_sign (hℓ : 0 < ℓ) (h₁ : ℓ < 1) (hℓm : ℓ < m) (hγ : 0 < γ) :
    (m < (ℓ - 1) / log ℓ → ∃ r ∈ Ioo m 1, collapseThreshold ℓ m γ r = 0 ∧
      (∀ x ∈ Ioo m 1, collapseThreshold ℓ m γ x = 0 → x = r) ∧
      ∀ x ∈ Ioc 0 1, 0 < collapseThreshold ℓ m γ x ↔ x ∈ Ioo ℓ r) ∧
    ((ℓ - 1) / log ℓ < m → ∀ x ∈ Ioc 0 1, 0 < collapseThreshold ℓ m γ x ↔ ℓ < x) := by
  let f := fun x => firstIntegral m γ x 0
  have hm := hℓ.trans hℓm
  obtain ⟨hinc, hdec⟩ := axis_monotonicity (γ := γ) hm
  have level (x : ℝ) (hx : 0 < x) : collapseThreshold ℓ m γ x = γ * (f x - f ℓ) := by
    simpa [f] using collapseThreshold_sub (m := m) (y := 0) hℓ hγ hx
  have hlog := log_neg hℓ h₁
  have hleft : ℓ ∈ Ioc 0 m := ⟨hℓ, hℓm.le⟩
  constructor
  · intro h
    have hlow : f 1 < f ℓ := by
      simp only [f, firstIntegral, log_one, mul_zero, zero_div, sub_zero]
      linarith [(lt_div_iff_of_neg hlog).mp h]
    have hm₁ : m < 1 := by
      by_contra! hm'
      exact hlow.not_ge (hinc.monotoneOn hleft ⟨zero_lt_one, hm'⟩ h₁.le)
    have hc : ContinuousOn f (Icc m 1) := by
      intro x hx
      have hp := hm.trans_le hx.1
      unfold f firstIntegral
      fun_prop (disch := exact hp.ne')
    obtain ⟨r, hr, he⟩ := intermediate_value_Ioo' hm₁.le hc
      (show f ℓ ∈ Ioo (f 1) (f m) from ⟨hlow, hinc hleft ⟨hm, le_rfl⟩ hℓm⟩)
    refine ⟨r, hr, by rw [level r (hm.trans hr.1), he, sub_self, mul_zero], ?_, ?_⟩
    · intro x hx hz
      rw [level x (hm.trans hx.1), mul_eq_zero, or_iff_right hγ.ne', sub_eq_zero] at hz
      exact hdec.injOn hx.1.le hr.1.le (hz.trans he.symm)
    · intro x hx
      rw [level x hx.1, mul_pos_iff_of_pos_left hγ, sub_pos, mem_Ioo]
      rcases le_total x m with hxm | hmx
      · exact (hinc.lt_iff_lt hleft ⟨hx.1, hxm⟩).trans (and_iff_left (hxm.trans_lt hr.1)).symm
      · rw [← he]
        exact (hdec.lt_iff_gt hr.1.le hmx).trans (and_iff_right (hℓm.trans_le hmx)).symm
  · intro h x hx
    rw [level x hx.1, mul_pos_iff_of_pos_left hγ, sub_pos]
    rcases le_total x m with hxm | hmx
    · exact hinc.lt_iff_lt hleft ⟨hx.1, hxm⟩
    have hhigh : f ℓ < f 1 := by
      simp only [f, firstIntegral, log_one, mul_zero, zero_div, sub_zero]
      linarith [(div_lt_iff_of_neg hlog).mp h]
    exact iff_of_true (hhigh.trans_le (hdec.antitoneOn hmx (hmx.trans hx.2) hx.2))
      (hℓm.trans_le hmx)

end Domains.Biology.PopulationDynamics.BazykinBerezovskaya
