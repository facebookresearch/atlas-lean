/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import MathlibExt.Dynamics.EquilibriumStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.ODE.Basic
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.Analysis.ODE.LinearizedStability
import MathlibExt.LinearAlgebra.Matrix.HurwitzBlockTriangular
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.IntermediateValue
import Physlib.Mathematics.ForMathlib.FDerivCurry

/-!
# The chemostat with planktonic and aggregated biomass

In this chemostat the biomass occurs in two forms: planktonic (free) biomass `u` and aggregated
biomass `v` (flocs, or biomass attached to a support). Both forms consume the substrate `s`, with
unit yields and growth rates `μu`, `μv`, and leave the vessel at their removal rates `Du`, `Dv`;
free biomass attaches at the specific rate `α(u, v)` and aggregated biomass detaches at the
specific rate `β(v)`. The substrate enters at concentration `Sin` and leaves at the dilution
rate `D`:

  `s' = D (Sin - s) - μu(s) u - μv(s) v`,
  `u' = μu(s) u - Du u - α(u, v) u + β(v) v`,
  `v' = μv(s) v - Dv v + α(u, v) u - β(v) v`.

A state is a point `y : Fin 3 → ℝ` with `y 0 = s`, `y 1 = u` and `y 2 = v`, and `Fin 3 → ℝ`
carries the maximum norm.

## Main results

Each result holds under the hypotheses written out in its own docstring; the summaries below leave
most of them out.

* `aggregatedField`: the right-hand side above.
* `aggregatedField_forward_invariant`: for locally Lipschitz growth rates and attachment and
  detachment fluxes `α(u, v) u` and `β(v) v`, a solution that starts in the closed nonnegative
  orthant stays there, and its total mass `s + u + v` stays at most the larger of its initial
  value and `D Sin / min D Du Dv`.
* `aggregatedField_steady_state_one_form`: no nonnegative steady state carries exactly one of the
  two forms.
* `existsUnique_coexistence_iff`: for `α(u, v) = a (u + v)`, `β = b` with `a, b > 0` and
  `Du = Dv = D`, there is exactly one steady state with both forms present iff `D < μu(Sin)`;
  `isLocallyExponentiallyStable_coexistence`: such a steady state is locally exponentially stable.
* `aggregatedFractionRate`, `aggregatedFreeFraction`: the attachment and detachment term
  `g(x, p)` of the dynamics of the free fraction `p = u / x` of the total biomass `x = u + v`, and
  a zero `p̄(x)` of `g(x, ·)` in `(0, 1)`; `aggregatedFreeFraction_slow_manifold`: for `x > 0`
  this zero exists and is unique in `[0, 1]`, `p̄` is strictly decreasing on `(0, ∞)`, and the
  fast equation `p' = g(x, p) / ε` has `p̄(x)` as a globally asymptotically stable equilibrium on
  `[0, 1]`; `aggregatedFreeFraction_contDiffOn`: for `α` and `β` continuously differentiable on
  `(0, ∞)²` and `(0, ∞)`, `p̄` is `C¹` on `(0, ∞)`; `aggregatedFreeFraction_linear`:
  `p̄(x) = 1 / (1 + a x / b)` for `α(u, v) = a (u + v)` and `β = b`.
* `aggregatedGrowth`, `aggregatedRemoval`, `aggregatedReducedField`: the density-dependent growth
  rate `μ(s, x)`, the density-dependent removal rate `d(x)` and the reduced chemostat
  `s' = D (Sin - s) - μ(s, x) x`, `x' = μ(s, x) x - d(x) x`;
  `aggregatedGrowth_aggregatedRemoval`: `μ(s, ·)` is strictly decreasing for `s > 0`, `d` is
  constant when `Du = Dv` and strictly decreasing when `Dv < Du`.

The convergence of the full system to the reduced one when attachment and detachment are fast is
the target
`WantedExt.Biology.AggregatedBiomassChemostatWanted.tendstoUniformlyOn_aggregatedReduction`.

## Implementation notes

The rates are functions on `ℝ` (on `ℝ × ℝ` for `α`, curried). Apart from regularity (local
Lipschitz continuity, continuity, differentiability or continuous differentiability of the rates
or of the fluxes `α(u, v) u` and `β(v) v`, as each statement says), the hypotheses constrain them
on `[0, ∞)` only. Local exponential stability is
`MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`, relative to the solutions defined on
`[0, ∞)`. Each definition comes with an unfolding lemma (`aggregatedField_apply_zero`,
`aggregatedFractionRate_def` and so on).

## References

* [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (not read;
  unverified)][rapaport2018aggregated]
-/

public section

open Set Filter Topology
open MathlibExt.Analysis.ODE (IsLocallyExponentiallyStable)
open MathlibExt.Dynamics.EquilibriumStability (IsGloballyStable)

namespace Domains.Biology.Dynamics.AggregatedBiomassChemostat

/-- **Chemostat with planktonic and aggregated biomass.** A state $y$ has three coordinates: the
substrate concentration $s = y_0$, the planktonic (free) biomass $u = y_1$ and the aggregated
biomass $v = y_2$. Given growth rates $\mu_u, \mu_v : \mathbb{R} \to \mathbb{R}$ of the two forms, a
specific attachment rate $\alpha : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ of free biomass, a
specific detachment rate $\beta : \mathbb{R} \to \mathbb{R}$ of aggregated biomass, a dilution rate
$D$, an input substrate concentration $S_{in}$ and removal rates $D_u$, $D_v$ of the two forms, the
vector field at $y$ is
$$
\bigl(D(S_{in} - s) - \mu_u(s)\,u - \mu_v(s)\,v,\;
\mu_u(s)\,u - D_u u - \alpha(u, v)\,u + \beta(v)\,v,\;
\mu_v(s)\,v - D_v v + \alpha(u, v)\,u - \beta(v)\,v\bigr),
$$
with unit yields. No sign or regularity condition is imposed.

Source: introduced here, for the model (2.2) of [A. Rapaport, *Properties of the chemostat model
with aggregated biomass* (§2, p. 3) (not read; unverified)][rapaport2018aggregated], which is stated
there for positive $D$, $S_{in}$, $D_u$, $D_v$ and smooth growth rates that vanish at $0$ and are
positive away from $0$. -/
def aggregatedField (μu μv : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (D Sin Du Dv : ℝ)
    (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![D * (Sin - y 0) - μu (y 0) * y 1 - μv (y 0) * y 2,
    μu (y 0) * y 1 - Du * y 1 - α (y 1) (y 2) * y 1 + β (y 2) * y 2,
    μv (y 0) * y 2 - Dv * y 2 + α (y 1) (y 2) * y 1 - β (y 2) * y 2]

section Field

variable {μu μv β : ℝ → ℝ} {α : ℝ → ℝ → ℝ} {D Sin Du Dv : ℝ}

-- Unfolding lemmas for `aggregatedField`, one per coordinate, for use outside this module.
@[simp]
theorem aggregatedField_apply_zero (y : Fin 3 → ℝ) :
    aggregatedField μu μv α β D Sin Du Dv y 0 =
      D * (Sin - y 0) - μu (y 0) * y 1 - μv (y 0) * y 2 := by
  simp [aggregatedField]

@[simp]
theorem aggregatedField_apply_one (y : Fin 3 → ℝ) :
    aggregatedField μu μv α β D Sin Du Dv y 1 =
      μu (y 0) * y 1 - Du * y 1 - α (y 1) (y 2) * y 1 + β (y 2) * y 2 := by
  simp [aggregatedField]

@[simp]
theorem aggregatedField_apply_two (y : Fin 3 → ℝ) :
    aggregatedField μu μv α β D Sin Du Dv y 2 =
      μv (y 0) * y 2 - Dv * y 2 + α (y 1) (y 2) * y 1 - β (y 2) * y 2 := by
  simp [aggregatedField]

/-- The field is locally Lipschitz when its rates are. -/
private theorem locallyLipschitz_aggregatedField (hμu : LocallyLipschitz μu)
    (hμv : LocallyLipschitz μv) (hα : LocallyLipschitz (fun q : ℝ × ℝ => α q.1 q.2 * q.1))
    (hβ : LocallyLipschitz fun v => β v * v) :
    LocallyLipschitz (aggregatedField μu μv α β D Sin Du Dv) := by
  have hp : ∀ i : Fin 3, LocallyLipschitz fun y : Fin 3 → ℝ => y i := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).lipschitzWith.locallyLipschitz
  -- The field is a polynomial map of the state, the growth rates and the two fluxes.
  set G : (Fin 3 → ℝ) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ := fun y =>
    (y 0, y 1, y 2, μu (y 0), μv (y 0), α (y 1) (y 2) * y 1, β (y 2) * y 2) with hGdef
  set Φ : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ → Fin 3 → ℝ := fun w =>
    ![D * (Sin - w.1) - w.2.2.2.1 * w.2.1 - w.2.2.2.2.1 * w.2.2.1,
      w.2.2.2.1 * w.2.1 - Du * w.2.1 - w.2.2.2.2.2.1 + w.2.2.2.2.2.2,
      w.2.2.2.2.1 * w.2.2.1 - Dv * w.2.2.1 + w.2.2.2.2.2.1 - w.2.2.2.2.2.2]
    with hΦdef
  have c0 : ContDiff ℝ 1 fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      D * (Sin - w.1) - w.2.2.2.1 * w.2.1 - w.2.2.2.2.1 * w.2.2.1 := by fun_prop
  have c1 : ContDiff ℝ 1 fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      w.2.2.2.1 * w.2.1 - Du * w.2.1 - w.2.2.2.2.2.1 + w.2.2.2.2.2.2 := by
    fun_prop
  have c2 : ContDiff ℝ 1 fun w : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
      w.2.2.2.2.1 * w.2.2.1 - Dv * w.2.2.1 + w.2.2.2.2.2.1 - w.2.2.2.2.2.2 := by
    fun_prop
  have hΦ : ContDiff ℝ 1 Φ := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    exacts [c0, c1, c2]
  have hG : LocallyLipschitz G :=
    (hp 0).prodMk ((hp 1).prodMk ((hp 2).prodMk ((hμu.comp (hp 0)).prodMk
      ((hμv.comp (hp 0)).prodMk ((hα.comp ((hp 1).prodMk (hp 2))).prodMk (hβ.comp (hp 2)))))))
  have hEq : aggregatedField μu μv α β D Sin Du Dv = Φ ∘ G := by
    funext y
    ext i
    fin_cases i <;> rfl
  rw [hEq]
  exact hΦ.locallyLipschitz.comp hG

/-- On each face of the closed orthant, the field's coordinate normal to the face is nonnegative. -/
private theorem aggregatedField_face_nonneg (hμu0 : μu 0 = 0) (hμv0 : μv 0 = 0)
    (hα0 : ∀ u, 0 < u → 0 < α u 0) (hβ0 : ∀ v, 0 < v → 0 < β v) (hDSin : 0 ≤ D * Sin)
    {y : Fin 3 → ℝ} (hy : ∀ j, 0 ≤ y j) {i : Fin 3} (hi : y i = 0) :
    0 ≤ aggregatedField μu μv α β D Sin Du Dv y i := by
  fin_cases i
  · change y 0 = 0 at hi
    change 0 ≤ aggregatedField μu μv α β D Sin Du Dv y 0
    simp only [aggregatedField_apply_zero, hi, hμu0, hμv0]
    linarith
  · change y 1 = 0 at hi
    change 0 ≤ aggregatedField μu μv α β D Sin Du Dv y 1
    simp only [aggregatedField_apply_one, hi, mul_zero, sub_zero, zero_add]
    rcases (hy 2).eq_or_lt with h | h
    · rw [← h, mul_zero]
    · exact (mul_pos (hβ0 _ h) h).le
  · change y 2 = 0 at hi
    change 0 ≤ aggregatedField μu μv α β D Sin Du Dv y 2
    simp only [aggregatedField_apply_two, hi, mul_zero, sub_zero, zero_add]
    rcases (hy 1).eq_or_lt with h | h
    · rw [← h, mul_zero]
    · exact (mul_pos (hα0 _ h) h).le

/-- **Forward invariance of the nonnegative orthant and bounded solutions.** Consider the chemostat
with substrate concentration $s$, planktonic (free) biomass $u$ and aggregated biomass $v$,
$$
\dot s = D(S_{in} - s) - \mu_u(s)\,u - \mu_v(s)\,v,\quad
\dot u = \mu_u(s)\,u - D_u u - \alpha(u, v)\,u + \beta(v)\,v,\quad
\dot v = \mu_v(s)\,v - D_v v + \alpha(u, v)\,u - \beta(v)\,v,
$$
where the growth rates $\mu_u, \mu_v : \mathbb{R} \to \mathbb{R}$ are locally Lipschitz, the
specific attachment rate $\alpha : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ and the specific
detachment rate $\beta : \mathbb{R} \to \mathbb{R}$ have locally Lipschitz fluxes
$(u, v) \mapsto \alpha(u, v)\,u$ and $v \mapsto \beta(v)\,v$, $\mu_u(0) = \mu_v(0) = 0$,
$\alpha(u, 0) > 0$ for $u > 0$, $\beta(v) > 0$ for $v > 0$, the dilution rate $D$ and the removal
rates $D_u$, $D_v$ are positive, and the input substrate concentration satisfies $S_{in} \ge 0$. The
rates $\alpha$ and $\beta$ enter the right-hand side only through these two fluxes, whose local
Lipschitz continuity is assumed so that the right-hand side is locally Lipschitz. Let
$m = \min(D, D_u, D_v)$. Let $I$ be an interval containing $0$, and let
$t \mapsto (s(t), u(t), v(t))$ solve the system on $I$, with derivatives taken within $I$, starting
from a state with $s(0), u(0), v(0) \ge 0$. Then at every $t \in I$ with $t \ge 0$,
$s(t), u(t), v(t) \ge 0$ and
$s(t) + u(t) + v(t) \le \max\bigl(s(0) + u(0) + v(0),\ D S_{in}/m\bigr)$: the closed nonnegative
orthant is forward invariant, and the total mass stays at most this bound.

Source: [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (Lemma 1, p. 3,
with its proof, p. 4) (not read; unverified)][rapaport2018aggregated] for the forward invariance and
the boundedness of the solutions, which it states there under the standing assumptions of its
§2 (positive $D$, $S_{in}$, $D_u$, $D_v$; smooth growth rates that vanish at $0$ and are positive
away from $0$, p. 3), without stating the regularity of $\alpha$ and $\beta$. The explicit bound
with $m$ is derived here. -/
theorem aggregatedField_forward_invariant (hμu : LocallyLipschitz μu)
    (hμv : LocallyLipschitz μv) (hα : LocallyLipschitz fun q : ℝ × ℝ => α q.1 q.2 * q.1)
    (hβ : LocallyLipschitz fun v => β v * v) (hμu0 : μu 0 = 0)
    (hμv0 : μv 0 = 0) (hα0 : ∀ u, 0 < u → 0 < α u 0) (hβ0 : ∀ v, 0 < v → 0 < β v)
    (hSin : 0 ≤ Sin) (hD : 0 < D) (hDu : 0 < Du) (hDv : 0 < Dv) {I : Set ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) {y : ℝ → Fin 3 → ℝ}
    (hy : IsIntegralCurveOn y (fun _ => aggregatedField μu μv α β D Sin Du Dv) I)
    (hy0 : 0 ≤ y 0) {t : ℝ} (ht : t ∈ I) (ht0 : 0 ≤ t) :
    0 ≤ y t ∧ y t 0 + y t 1 + y t 2 ≤
      max (y 0 0 + y 0 1 + y 0 2) (D * Sin / min D (min Du Dv)) := by
  set F := aggregatedField μu μv α β D Sin Du Dv
  set m := min D (min Du Dv) with hm
  have hm0 : 0 < m := lt_min hD (lt_min hDu hDv)
  have hmD : m ≤ D := min_le_left _ _
  have hmDu : m ≤ Du := (min_le_right _ _).trans (min_le_left _ _)
  have hmDv : m ≤ Dv := (min_le_right _ _).trans (min_le_right _ _)
  have hseg : Icc 0 t ⊆ I := hI.out h0 ht
  have hcurve : ∀ τ ∈ Icc 0 t, HasDerivWithinAt y (F (y τ)) (Icc 0 t) τ :=
    fun τ hτ => (hy τ (hseg hτ)).mono hseg
  -- Nonnegativity: the field is locally Lipschitz and points into the orthant on each face.
  have hF : LocallyLipschitz F := locallyLipschitz_aggregatedField hμu hμv hα hβ
  have hnonneg : ∀ τ ∈ Icc 0 t, 0 ≤ y τ := fun τ hτ i =>
    MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward
      (f := fun _ => F) hI
      (fun _ _ _ _ _ R => by
        obtain ⟨L, hL⟩ := hF.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
          (isCompact_closedBall (0 : Fin 3 → ℝ) R)
        exact ⟨L, fun _ _ => hL⟩)
      (fun _ _ _ hz _ hj => aggregatedField_face_nonneg hμu0 hμv0 hα0 hβ0
        (mul_nonneg hD.le hSin) hz hj)
      hy h0 (fun j => hy0 j) τ (hseg hτ) hτ.1 i
  refine ⟨hnonneg t ⟨ht0, le_rfl⟩, ?_⟩
  -- The total mass `Z` satisfies `Z' ≤ D Sin - m Z` on `[0, t]`; Grönwall's inequality bounds it.
  set Z : ℝ → ℝ := fun τ => y τ 0 + y τ 1 + y τ 2 with hZdef
  set Z' : ℝ → ℝ := fun τ => D * (Sin - y τ 0) - Du * y τ 1 - Dv * y τ 2 with hZ'def
  have hZ : ∀ τ ∈ Icc 0 t, HasDerivWithinAt Z (Z' τ) (Icc 0 t) τ := by
    intro τ hτ
    have h := hasDerivWithinAt_pi.1 (hcurve τ hτ)
    refine (((h 0).add (h 1)).add (h 2)).congr_deriv ?_
    simp only [F, aggregatedField_apply_zero, aggregatedField_apply_one,
      aggregatedField_apply_two, Z']
    ring
  have hbound := le_gronwallBound_of_liminf_deriv_right_le (f := Z) (f' := Z') (δ := Z 0)
    (K := -m) (ε := D * Sin) (a := 0) (b := t)
    (fun τ hτ => (hZ τ hτ).continuousWithinAt)
    (fun τ hτ r hr => by
      have hnhds : Icc 0 t ∈ 𝓝[Ici τ] τ :=
        mem_of_superset (Ico_mem_nhdsGE hτ.2) (Ico_subset_Icc_self.trans
          (Icc_subset_Icc_left hτ.1))
      simpa only [slope, vsub_eq_sub, smul_eq_mul] using
        ((hZ τ (Ico_subset_Icc_self hτ)).mono_of_mem_nhdsWithin hnhds).liminf_right_slope_le hr)
    le_rfl
    (fun τ hτ => by
      have hτ' := hnonneg τ (Ico_subset_Icc_self hτ)
      have h0' : 0 ≤ y τ 0 := hτ' 0
      have h1' : 0 ≤ y τ 1 := hτ' 1
      have h2' : 0 ≤ y τ 2 := hτ' 2
      simp only [Z, Z']
      nlinarith [mul_le_mul_of_nonneg_right hmD h0', mul_le_mul_of_nonneg_right hmDu h1',
        mul_le_mul_of_nonneg_right hmDv h2'])
    t ⟨ht0, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hm0.ne')] at hbound
  simp only [sub_zero] at hbound
  set e := Real.exp (-m * t) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hrw : D * Sin / -m * (e - 1) = (1 - e) * (D * Sin / m) := by
    rw [div_neg]; ring
  rw [hrw] at hbound
  calc Z t ≤ Z 0 * e + (1 - e) * (D * Sin / m) := hbound
    _ ≤ max (Z 0) (D * Sin / m) * e + (1 - e) * max (Z 0) (D * Sin / m) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) he0.le)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
    _ = max (Z 0) (D * Sin / m) := by ring

/-- **No steady state with only one form of biomass.** For the chemostat with substrate
concentration $s$, planktonic (free) biomass $u$ and aggregated biomass $v$,
$$
\dot s = D(S_{in} - s) - \mu_u(s)\,u - \mu_v(s)\,v,\quad
\dot u = \mu_u(s)\,u - D_u u - \alpha(u, v)\,u + \beta(v)\,v,\quad
\dot v = \mu_v(s)\,v - D_v v + \alpha(u, v)\,u - \beta(v)\,v,
$$
assume that the specific attachment rate satisfies $\alpha(u, 0) > 0$ for $u > 0$ and the specific
detachment rate satisfies $\beta(v) > 0$ for $v > 0$; the growth rates $\mu_u, \mu_v$ and the reals
$D$, $S_{in}$, $D_u$, $D_v$ are arbitrary. If $(s, u, v)$ is a steady state (a zero of the
right-hand side) with $u \ge 0$ and $v \ge 0$, then $u = 0$ exactly when $v = 0$: a nonnegative
steady state carries either both forms of biomass or neither.

Source: [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (§3, p. 6) (not
read; unverified)][rapaport2018aggregated], which observes it there for the steady states of the
reduced system (3.4), with equal removal rates $D = D_u = D_v$ and under its Assumptions 2.1. -/
theorem aggregatedField_steady_state_one_form (hα0 : ∀ u, 0 < u → 0 < α u 0)
    (hβ0 : ∀ v, 0 < v → 0 < β v) {y : Fin 3 → ℝ} (hu : 0 ≤ y 1) (hv : 0 ≤ y 2)
    (hy : aggregatedField μu μv α β D Sin Du Dv y = 0) : y 1 = 0 ↔ y 2 = 0 := by
  have h1 := congrFun hy 1
  have h2 := congrFun hy 2
  simp only [aggregatedField_apply_one, aggregatedField_apply_two, Pi.zero_apply] at h1 h2
  constructor
  · intro h
    rw [h] at h1
    by_contra hne
    have hpos : 0 < y 2 := lt_of_le_of_ne hv (Ne.symm hne)
    have := mul_pos (hβ0 _ hpos) hpos
    simp only [mul_zero, sub_zero, zero_add] at h1
    linarith
  · intro h
    rw [h] at h2
    by_contra hne
    have hpos : 0 < y 1 := lt_of_le_of_ne hu (Ne.symm hne)
    have := mul_pos (hα0 _ hpos) hpos
    simp only [mul_zero, sub_zero, zero_add] at h2
    linarith

end Field

section Coexistence

variable {μu μv : ℝ → ℝ} {a b D Sin : ℝ}

/-- The equation in the substrate `s` that a coexistence steady state with linear attachment
`a (u + v)`, constant detachment `b` and equal removal rates `D` satisfies. -/
private def coexistenceGap (μu μv : ℝ → ℝ) (a b D Sin s : ℝ) : ℝ :=
  a * (Sin - s) * (D - μv s) - (μu s - D) * (b + D - μv s)

/-- The state with substrate `s` whose biomass forms solve the steady-state equations. -/
private noncomputable def coexistenceState (μu μv : ℝ → ℝ) (D Sin s : ℝ) : Fin 3 → ℝ :=
  ![s, (Sin - s) * (D - μv s) / (μu s - μv s), (Sin - s) * (μu s - D) / (μu s - μv s)]

/-- What a coexistence steady state satisfies. -/
private theorem coexistence_necessary (hD : 0 < D) (hμu0 : μu 0 = 0) (hμv0 : μv 0 = 0)
    (hμuv : ∀ s, 0 < s → μv s < μu s) {y : Fin 3 → ℝ} (hs : 0 ≤ y 0) (hu : 0 < y 1)
    (hv : 0 < y 2)
    (hy : aggregatedField μu μv (fun u v => a * (u + v)) (fun _ => b) D Sin D D y = 0) :
    0 < y 0 ∧ y 0 < Sin ∧ μv (y 0) < D ∧ D < μu (y 0) ∧
      coexistenceGap μu μv a b D Sin (y 0) = 0 ∧ y = coexistenceState μu μv D Sin (y 0) := by
  have e0 := congrFun hy 0
  have e1 := congrFun hy 1
  have e2 := congrFun hy 2
  simp only [aggregatedField_apply_zero, aggregatedField_apply_one, aggregatedField_apply_two,
    Pi.zero_apply] at e0 e1 e2
  have hsum : y 1 + y 2 = Sin - y 0 := by
    have h : D * (Sin - y 0 - y 1 - y 2) = 0 := by linear_combination e0 + e1 + e2
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hD.ne'
    · linarith
  have hlin : (μu (y 0) - D) * y 1 + (μv (y 0) - D) * y 2 = 0 := by linear_combination e1 + e2
  have hs0 : 0 < y 0 := by
    rcases hs.eq_or_lt with h | h
    · rw [← h, hμu0, hμv0] at hlin
      nlinarith
    · exact h
  have hgt := hμuv _ hs0
  have hpu : D < μu (y 0) := by
    refine lt_of_not_ge fun hle => ?_
    nlinarith [mul_nonneg (sub_nonneg.2 hle) hu.le, mul_pos (show 0 < D - μv (y 0) by linarith) hv]
  have hqv : μv (y 0) < D := by
    refine lt_of_not_ge fun hle => ?_
    nlinarith [mul_pos (sub_pos.2 hpu) hu, mul_nonneg (sub_nonneg.2 hle) hv.le]
  have hgap : coexistenceGap μu μv a b D Sin (y 0) = 0 := by
    have h : coexistenceGap μu μv a b D Sin (y 0) * y 1 = 0 := by
      unfold coexistenceGap
      linear_combination -(D - μv (y 0)) * e1 - a * (D - μv (y 0)) * y 1 * hsum - b * hlin
    rcases mul_eq_zero.1 h with h | h
    · exact h
    · exact absurd h hu.ne'
  refine ⟨hs0, by linarith, hqv, hpu, hgap, ?_⟩
  have hΔ : μu (y 0) - μv (y 0) ≠ 0 := (sub_pos.2 hgt).ne'
  ext i
  fin_cases i
  · rfl
  · change y 1 = (Sin - y 0) * (D - μv (y 0)) / (μu (y 0) - μv (y 0))
    rw [eq_div_iff hΔ]
    linear_combination hlin + (D - μv (y 0)) * hsum
  · change y 2 = (Sin - y 0) * (μu (y 0) - D) / (μu (y 0) - μv (y 0))
    rw [eq_div_iff hΔ]
    linear_combination (μu (y 0) - D) * hsum - hlin

/-- The candidate state is a coexistence steady state when its substrate solves the equation. -/
private theorem coexistence_sufficient {s : ℝ} (hs0 : 0 < s) (hsS : s < Sin) (hqv : μv s < D)
    (hpu : D < μu s) (hgap : coexistenceGap μu μv a b D Sin s = 0) :
    0 ≤ coexistenceState μu μv D Sin s 0 ∧ 0 < coexistenceState μu μv D Sin s 1 ∧
      0 < coexistenceState μu μv D Sin s 2 ∧
      aggregatedField μu μv (fun u v => a * (u + v)) (fun _ => b) D Sin D D
        (coexistenceState μu μv D Sin s) = 0 := by
  have hΔ : 0 < μu s - μv s := by linarith
  have hΔ' : μu s - μv s ≠ 0 := hΔ.ne'
  have hx : 0 < Sin - s := by linarith
  refine ⟨hs0.le, div_pos (mul_pos hx (by linarith)) hΔ, div_pos (mul_pos hx (by linarith)) hΔ,
    ?_⟩
  set u := (Sin - s) * (D - μv s) / (μu s - μv s) with hu
  set v := (Sin - s) * (μu s - D) / (μu s - μv s) with hv
  have huv : u + v = Sin - s := by
    rw [hu, hv]
    field_simp
    ring
  have h0 : D * (Sin - s) - μu s * u - μv s * v = 0 := by
    rw [hu, hv]
    field_simp
    ring
  have h1 : μu s * u - D * u - a * (u + v) * u + b * v = 0 := by
    rw [huv]
    have : μu s * u - D * u - a * (Sin - s) * u + b * v =
        -((Sin - s) / (μu s - μv s)) * coexistenceGap μu μv a b D Sin s := by
      rw [hu, hv]
      unfold coexistenceGap
      field_simp
      ring
    rw [this, hgap, mul_zero]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · change μv s * v - D * v + a * (u + v) * u - b * v = 0
    linear_combination -h0 - h1 - D * huv

/-- At most one substrate level solves the coexistence equation. -/
private theorem coexistence_substrate_unique (ha : 0 < a) (hb : 0 < b)
    (hμum : MonotoneOn μu (Ici 0)) (hμvm : MonotoneOn μv (Ici 0)) {s₁ s₂ : ℝ}
    (h₁ : 0 < s₁ ∧ μv s₁ < D ∧ D < μu s₁ ∧ coexistenceGap μu μv a b D Sin s₁ = 0)
    (h₂ : 0 < s₂ ∧ μv s₂ < D ∧ D < μu s₂ ∧ coexistenceGap μu μv a b D Sin s₂ = 0) :
    s₁ = s₂ := by
  suffices key : ∀ {s₁ s₂ : ℝ},
      (0 < s₁ ∧ μv s₁ < D ∧ D < μu s₁ ∧ coexistenceGap μu μv a b D Sin s₁ = 0) →
      (0 < s₂ ∧ μv s₂ < D ∧ D < μu s₂ ∧ coexistenceGap μu μv a b D Sin s₂ = 0) →
      s₁ < s₂ → False by
    rcases lt_trichotomy s₁ s₂ with h | h | h
    · exact (key h₁ h₂ h).elim
    · exact h
    · exact (key h₂ h₁ h).elim
  intro s₁ s₂ h₁ h₂ hlt
  obtain ⟨hs₁, hq₁, hp₁, hg₁⟩ := h₁
  obtain ⟨hs₂, hq₂, hp₂, hg₂⟩ := h₂
  have hA : μu s₁ ≤ μu s₂ := hμum hs₁.le hs₂.le hlt.le
  have hB : μv s₁ ≤ μv s₂ := hμvm hs₁.le hs₂.le hlt.le
  have e₁ : a * (Sin - s₁) = (μu s₁ - D) + (μu s₁ - D) * b / (D - μv s₁) := by
    unfold coexistenceGap at hg₁
    field_simp
    linear_combination hg₁
  have e₂ : a * (Sin - s₂) = (μu s₂ - D) + (μu s₂ - D) * b / (D - μv s₂) := by
    unfold coexistenceGap at hg₂
    field_simp
    linear_combination hg₂
  have hdiv : (μu s₁ - D) * b / (D - μv s₁) ≤ (μu s₂ - D) * b / (D - μv s₂) :=
    div_le_div₀ (mul_nonneg (by linarith) hb.le) (mul_le_mul_of_nonneg_right (by linarith) hb.le)
      (by linarith) (by linarith)
  nlinarith

/-- A substrate level solving the coexistence equation exists when `D < μu Sin`. -/
private theorem exists_coexistence_substrate (ha : 0 < a) (hb : 0 < b) (hD : 0 < D)
    (hSin : 0 ≤ Sin) (hμuc : ContinuousOn μu (Ici 0)) (hμvc : ContinuousOn μv (Ici 0))
    (hμvm : MonotoneOn μv (Ici 0)) (hμu0 : μu 0 = 0) (hμv0 : μv 0 = 0)
    (hμuv : ∀ s, 0 < s → μv s < μu s) (hlt : D < μu Sin) :
    ∃ s, 0 < s ∧ s < Sin ∧ μv s < D ∧ D < μu s ∧ coexistenceGap μu μv a b D Sin s = 0 := by
  set K := coexistenceGap μu μv a b D Sin with hK
  have hSin0 : 0 < Sin := by
    rcases hSin.eq_or_lt with h | h
    · rw [← h, hμu0] at hlt
      linarith
    · exact h
  have hKc : ContinuousOn K (Icc 0 Sin) := by
    have hu' := hμuc.mono fun z (hz : z ∈ Icc 0 Sin) => show z ∈ Ici 0 from hz.1
    have hv' := hμvc.mono fun z (hz : z ∈ Icc 0 Sin) => show z ∈ Ici 0 from hz.1
    change ContinuousOn (fun s => a * (Sin - s) * (D - μv s) - (μu s - D) * (b + D - μv s))
      (Icc 0 Sin)
    fun_prop
  have hK0 : 0 < K 0 := by
    simp only [hK, coexistenceGap, hμu0, hμv0, sub_zero, zero_sub, neg_mul, sub_neg_eq_add]
    positivity
  obtain ⟨s₂, hs₂0, hs₂S, hKs₂, hμvs₂⟩ : ∃ s₂, 0 < s₂ ∧ s₂ ≤ Sin ∧ K s₂ < 0 ∧ μv s₂ ≤ D := by
    by_cases hv : μv Sin < D
    · refine ⟨Sin, hSin0, le_rfl, ?_, hv.le⟩
      simp only [hK, coexistenceGap, sub_self, mul_zero, zero_mul, zero_sub]
      nlinarith
    · replace hv := not_lt.1 hv
      obtain ⟨l, hl, hlv⟩ := intermediate_value_Icc hSin0.le
        (hμvc.mono fun z (hz : z ∈ Icc 0 Sin) => show z ∈ Ici 0 from hz.1)
        (show D ∈ Icc (μv 0) (μv Sin) from ⟨by rw [hμv0]; exact hD.le, hv⟩)
      have hl0 : 0 < l := lt_of_le_of_ne hl.1 (by rintro rfl; rw [hμv0] at hlv; linarith)
      refine ⟨l, hl0, hl.2, ?_, hlv.le⟩
      have hgt := hμuv l hl0
      simp only [hK, coexistenceGap, hlv, sub_self, mul_zero, zero_sub]
      nlinarith
  obtain ⟨s, hs, hKs⟩ := intermediate_value_Icc' hs₂0.le (hKc.mono (Icc_subset_Icc_right hs₂S))
    (show (0 : ℝ) ∈ Icc (K s₂) (K 0) from ⟨hKs₂.le, hK0.le⟩)
  have hs0 : 0 < s := lt_of_le_of_ne hs.1 (by rintro rfl; linarith)
  have hss₂ : s < s₂ := lt_of_le_of_ne hs.2 (by rintro rfl; linarith)
  have hμvs : μv s ≤ D := (hμvm hs0.le hs₂0.le hs.2).trans hμvs₂
  have hgt := hμuv s hs0
  have hqv : μv s < D := by
    refine lt_of_le_of_ne hμvs fun heq => ?_
    simp only [hK, coexistenceGap, heq, sub_self, mul_zero, zero_sub] at hKs
    nlinarith
  have hpu : D < μu s := by
    refine lt_of_not_ge fun hle => ?_
    simp only [hK, coexistenceGap] at hKs
    nlinarith [mul_pos (mul_pos ha (show 0 < Sin - s by linarith)) (show 0 < D - μv s by linarith),
      mul_nonneg (sub_nonneg.2 hle) (show 0 ≤ b + D - μv s by linarith)]
  exact ⟨s, hs0, by linarith, hqv, hpu, hKs⟩

/-- **A unique coexistence steady state exactly below the washout threshold.** Consider the
chemostat with substrate concentration $s$, planktonic (free) biomass $u$ and aggregated biomass
$v$, with linear attachment rate $\alpha(u, v) = a(u + v)$, constant detachment rate $\beta(v) = b$
and equal removal rates $D_u = D_v = D$,
$$
\dot s = D(S_{in} - s) - \mu_u(s)\,u - \mu_v(s)\,v,\quad
\dot u = \mu_u(s)\,u - D\,u - a(u + v)\,u + b\,v,\quad
\dot v = \mu_v(s)\,v - D\,v + a(u + v)\,u - b\,v,
$$
where $a, b, D > 0$, the input substrate concentration satisfies $S_{in} \ge 0$, and the growth
rates $\mu_u, \mu_v : \mathbb{R} \to \mathbb{R}$ are continuous and nondecreasing on $[0, \infty)$,
vanish at $0$ and satisfy $\mu_v(s) < \mu_u(s)$ for $s > 0$. Call a steady state $(s, u, v)$ (a zero
of the right-hand side) a coexistence steady state when $s \ge 0$, $u > 0$ and $v > 0$. There is
exactly one coexistence steady state if and only if $D < \mu_u(S_{in})$.

Source: [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (Proposition 3.1,
p. 6, with its proof, pp. 6–8) (not read; unverified)][rapaport2018aggregated], which states it
there for smooth increasing growth rates and positive $S_{in}$. -/
theorem existsUnique_coexistence_iff (ha : 0 < a) (hb : 0 < b) (hD : 0 < D) (hSin : 0 ≤ Sin)
    (hμuc : ContinuousOn μu (Ici 0)) (hμvc : ContinuousOn μv (Ici 0))
    (hμum : MonotoneOn μu (Ici 0)) (hμvm : MonotoneOn μv (Ici 0)) (hμu0 : μu 0 = 0)
    (hμv0 : μv 0 = 0) (hμuv : ∀ s, 0 < s → μv s < μu s) :
    (∃! y : Fin 3 → ℝ, 0 ≤ y 0 ∧ 0 < y 1 ∧ 0 < y 2 ∧
        aggregatedField μu μv (fun u v => a * (u + v)) (fun _ => b) D Sin D D y = 0) ↔
      D < μu Sin := by
  constructor
  · rintro ⟨y, ⟨hs, hu, hv, hy⟩, -⟩
    obtain ⟨hs0, hsS, -, hpu, -, -⟩ := coexistence_necessary hD hμu0 hμv0 hμuv hs hu hv hy
    exact hpu.trans_le (hμum hs0.le hSin hsS.le)
  · intro hlt
    obtain ⟨s, hs0, hsS, hqv, hpu, hgap⟩ :=
      exists_coexistence_substrate ha hb hD hSin hμuc hμvc hμvm hμu0 hμv0 hμuv hlt
    refine ⟨coexistenceState μu μv D Sin s, coexistence_sufficient hs0 hsS hqv hpu hgap, ?_⟩
    rintro y ⟨hs', hu', hv', hy'⟩
    obtain ⟨hs0', -, hqv', hpu', hgap', hyeq⟩ :=
      coexistence_necessary hD hμu0 hμv0 hμuv hs' hu' hv' hy'
    have : y 0 = s := coexistence_substrate_unique ha hb hμum hμvm ⟨hs0', hqv', hpu', hgap'⟩
      ⟨hs0, hqv, hpu, hgap⟩
    rw [hyeq, this]

/-- **The coexistence steady state is locally exponentially stable.** Consider the chemostat with
substrate concentration $s$, planktonic (free) biomass $u$ and aggregated biomass $v$, with
attachment rate $\alpha(u, v) = a(u + v)$, constant detachment rate $\beta(v) = b$ and equal removal
rates $D_u = D_v = D$,
$$
\dot s = D(S_{in} - s) - \mu_u(s)\,u - \mu_v(s)\,v,\quad
\dot u = \mu_u(s)\,u - D\,u - a(u + v)\,u + b\,v,\quad
\dot v = \mu_v(s)\,v - D\,v + a(u + v)\,u - b\,v,
$$
where $a$ and $S_{in}$ are real, $b, D > 0$, and the growth rates
$\mu_u, \mu_v : \mathbb{R} \to \mathbb{R}$ are nondecreasing on $[0, \infty)$ and differentiable on
$(0, \infty)$, vanish at $0$ and satisfy $\mu_v(s) < \mu_u(s)$ for $s > 0$. Let
$E = (s^*, u^*, v^*)$ be a steady state (a zero of the right-hand side) with $s^* \ge 0$, $u^* > 0$
and $v^* > 0$. Then $E$ is locally exponentially stable for the maximum norm $\|\cdot\|$ on
$\mathbb{R}^3$: there are $r, C, \kappa > 0$ such that every solution $Y$ of the system that is
defined on $[0, \infty)$, with two-sided derivatives at every $t \ge 0$, and has $\|Y(0) - E\| < r$
satisfies $\|Y(t) - E\| \le C e^{-\kappa t}\,\|Y(0) - E\|$ for all $t \ge 0$. The statement concerns
the solutions defined on $[0, \infty)$; it does not assert that they exist.

Source: [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (Proposition 3.2,
p. 9, with its proof, pp. 9–10) (not read; unverified)][rapaport2018aggregated], which states it
there under the assumptions of its Proposition 3.1 (p. 6): $a, b > 0$, positive $D$ and $S_{in}$,
and smooth increasing growth rates. -/
theorem isLocallyExponentiallyStable_coexistence (hb : 0 < b) (hD : 0 < D)
    (hμud : DifferentiableOn ℝ μu (Ioi 0)) (hμvd : DifferentiableOn ℝ μv (Ioi 0))
    (hμum : MonotoneOn μu (Ici 0)) (hμvm : MonotoneOn μv (Ici 0)) (hμu0 : μu 0 = 0)
    (hμv0 : μv 0 = 0) (hμuv : ∀ s, 0 < s → μv s < μu s) {y : Fin 3 → ℝ} (hs : 0 ≤ y 0)
    (hu : 0 < y 1) (hv : 0 < y 2)
    (hy : aggregatedField μu μv (fun u v => a * (u + v)) (fun _ => b) D Sin D D y = 0) :
    IsLocallyExponentiallyStable
      (aggregatedField μu μv (fun u v => a * (u + v)) (fun _ => b) D Sin D D) y := by
  obtain ⟨hs0, -, hqv, hpu, -, -⟩ := coexistence_necessary hD hμu0 hμv0 hμuv hs hu hv hy
  have e1 := congrFun hy 1
  have e2 := congrFun hy 2
  simp only [aggregatedField_apply_one, aggregatedField_apply_two, Pi.zero_apply] at e1 e2
  set F := aggregatedField μu μv (fun u v => a * (u + v)) (fun _ => b) D Sin D D with hF
  have hdu : HasDerivAt μu (deriv μu (y 0)) (y 0) :=
    (hμud.differentiableAt (Ioi_mem_nhds hs0)).hasDerivAt
  have hdv : HasDerivAt μv (deriv μv (y 0)) (y 0) :=
    (hμvd.differentiableAt (Ioi_mem_nhds hs0)).hasDerivAt
  have hacc : AccPt (y 0) (𝓟 (Ici (0 : ℝ))) := (uniqueDiffOn_Ici 0 _ hs0.le).accPt
  have hdu0 : 0 ≤ deriv μu (y 0) := hdu.hasDerivWithinAt.nonneg_of_monotoneOn hacc hμum
  have hdv0 : 0 ≤ deriv μv (y 0) := hdv.hasDerivWithinAt.nonneg_of_monotoneOn hacc hμvm
  set du := deriv μu (y 0)
  set dv := deriv μv (y 0)
  -- The Jacobian matrix of the field at `y`, in the coordinates `(s, u, v)`.
  set J : Matrix (Fin 3) (Fin 3) ℝ :=
    !![-D - du * y 1 - dv * y 2, -μu (y 0), -μv (y 0);
      du * y 1, μu (y 0) - D - a * (2 * y 1 + y 2), b - a * y 1;
      dv * y 2, a * (2 * y 1 + y 2), μv (y 0) - D + a * y 1 - b] with hJ
  have hp : ∀ j : Fin 3, HasFDerivAt (fun z : Fin 3 → ℝ => z j)
      (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) y :=
    fun j => hasFDerivAt_apply j y
  have hU : HasFDerivAt (fun z : Fin 3 → ℝ => μu (z 0))
      (du • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) y :=
    hdu.comp_hasFDerivAt y (hp 0)
  have hV : HasFDerivAt (fun z : Fin 3 → ℝ => μv (z 0))
      (dv • (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) y :=
    hdv.comp_hasFDerivAt y (hp 0)
  have c0 : HasFDerivAt (fun z => F z 0)
      ((ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' J))) y := by
    have h := ((((hasFDerivAt_const Sin y).sub (hp 0)).const_mul D).sub (hU.mul (hp 1))).sub
      (hV.mul (hp 2))
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [hJ, dotProduct, Fin.sum_univ_three]
    ring
  have c1 : HasFDerivAt (fun z => F z 1)
      ((ContinuousLinearMap.proj 1 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' J))) y := by
    have h := (((hU.mul (hp 1)).sub ((hp 1).const_mul D)).sub
      ((((hp 1).add (hp 2)).const_mul a).mul (hp 1))).add ((hp 2).const_mul b)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [hJ, dotProduct, Fin.sum_univ_three]
    ring
  have c2 : HasFDerivAt (fun z => F z 2)
      ((ContinuousLinearMap.proj 2 : (Fin 3 → ℝ) →L[ℝ] ℝ).comp
        (LinearMap.toContinuousLinearMap (Matrix.toLin' J))) y := by
    have h := (((hV.mul (hp 2)).sub ((hp 2).const_mul D)).add
      ((((hp 1).add (hp 2)).const_mul a).mul (hp 1))).sub ((hp 2).const_mul b)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [hJ, dotProduct, Fin.sum_univ_three]
    ring
  have hFJ : HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) y := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    exacts [c0, c1, c2]
  -- The coordinates `(u, v, z)` with `z = s + u + v`, in which the field is block triangular.
  set P : Matrix (Fin 3) (Fin 3) ℝ := !![-1, -1, 1; 1, 0, 0; 0, 1, 0] with hP
  set Q : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 0, 1; 1, 1, 1] with hQ
  have hQP : ∀ w, Q.mulVec (P.mulVec w) = w := by
    intro w
    ext i
    fin_cases i <;> simp [hP, hQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hPQ : ∀ w, P.mulVec (Q.mulVec w) = w := by
    intro w
    ext i
    fin_cases i <;> simp [hP, hQ, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  let e : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
    ContinuousLinearEquiv.equivOfInverse (LinearMap.toContinuousLinearMap (Matrix.toLin' P))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' Q)) (fun w => by simp [hQP])
      (fun w => by simp [hPQ])
  set A : Matrix (Fin 3) (Fin 3) ℝ :=
    !![-du * y 1 + (μu (y 0) - D) - a * (2 * y 1 + y 2), -du * y 1 - a * y 1 + b, du * y 1;
      -dv * y 2 + a * (2 * y 1 + y 2), -dv * y 2 + (μv (y 0) - D) + a * y 1 - b, dv * y 2;
      0, 0, -D] with hA
  have hGA : HasFDerivAt (fun w => e.symm (F (e w)))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) (e.symm y) := by
    have h1 : HasFDerivAt F (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) (e (e.symm y)) := by
      rw [e.apply_symm_apply]
      exact hFJ
    have h2 := (e.symm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).hasFDerivAt.comp (e.symm y)
      (h1.comp (e.symm y) e.hasFDerivAt)
    refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => funext fun i => ?_)
    fin_cases i <;> simp [e, hP, hQ, hJ, hA, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  -- The trace and determinant of the upper left block.
  have hX : μu (y 0) - D - a * (y 1 + y 2) < 0 := by
    have h : (μu (y 0) - D - a * (y 1 + y 2)) * y 1 = -(b * y 2) := by linear_combination e1
    nlinarith [mul_pos hb hv]
  have hY : μv (y 0) - D - b < 0 := by linarith
  have hax : 0 < a * (y 1 + y 2) := by
    have h : a * (y 1 + y 2) * y 1 = -(μv (y 0) - D - b) * y 2 := by linear_combination e2
    exact (mul_pos_iff_of_pos_right hu).1 (h ▸ mul_pos (neg_pos.2 hY) hv)
  have hC : 0 < (μu (y 0) - D - a * (2 * y 1 + y 2)) * (μv (y 0) - D + a * y 1 - b) -
      (b - a * y 1) * (a * (2 * y 1 + y 2)) := by
    have hCv : ((μu (y 0) - D - a * (2 * y 1 + y 2)) * (μv (y 0) - D + a * y 1 - b) -
        (b - a * y 1) * (a * (2 * y 1 + y 2))) * y 2 =
        -((μu (y 0) - D) * (μv (y 0) - D - b) * y 2) := by
      linear_combination 2 * (μu (y 0) - D) * e2 - a * (2 * y 1 + y 2) * (e1 + e2)
    have hpos : 0 < -((μu (y 0) - D) * (μv (y 0) - D - b) * y 2) := by
      have := mul_pos (mul_pos (sub_pos.2 hpu) (neg_pos.2 hY)) hv
      linarith [show (μu (y 0) - D) * -(μv (y 0) - D - b) * y 2 =
        -((μu (y 0) - D) * (μv (y 0) - D - b) * y 2) by ring]
    rw [← hCv] at hpos
    exact (mul_pos_iff_of_pos_right hv).1 hpos
  have hHur : A.IsHurwitz := by
    rw [← Matrix.isHurwitz_transpose_iff]
    refine Matrix.isHurwitz_of_col_two_eq_zero _ (by simp [hA]) (by simp [hA])
      (by simp [hA]; linarith) ?_ ?_
    · simp [hA]
      nlinarith [mul_nonneg hdu0 hu.le, mul_nonneg hdv0 hv.le]
    · simp [hA]
      nlinarith [mul_nonneg (mul_nonneg hdu0 hu.le)
        (show 0 ≤ a * (y 1 + y 2) + b - (μv (y 0) - D) by linarith),
        mul_nonneg (mul_nonneg hdv0 hv.le) (show 0 ≤ a * (y 1 + y 2) + b - (μu (y 0) - D)
        by linarith)]
  have hG0 : (fun w => e.symm (F (e w))) (e.symm y) = 0 := by
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    rw [hy, map_zero]
  -- Lyapunov's indirect method in the new coordinates, transported back along `e`.
  exact IsLocallyExponentiallyStable.of_continuousLinearEquiv e
    (MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
      (f := fun w => e.symm (F (e w))) hG0 hGA hHur)

end Coexistence

section ScalarSign

variable {F : ℝ → ℝ} {lo a hi : ℝ}

/-- A solution of `p' = F(p)` on `[0, ∞)` that is in `[lo, a]` at a time `t₀ ≥ 0` stays above its
value at `t₀` and below `a` afterwards, when `F` is positive on `[lo, a)` and negative on `(a, hi]`.
-/
private theorem scalar_below_bounds (hlo : lo < a) (hhi : a < hi)
    (hpos : ∀ y ∈ Ico lo a, 0 < F y) (hneg : ∀ y ∈ Ioc a hi, F y < 0) {q : ℝ → ℝ}
    (hq : IsIntegralCurveOn q (fun _ => F) (Ici 0)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (h0 : q t₀ ∈ Icc lo a) {t : ℝ} (ht : t₀ ≤ t) : q t₀ ≤ q t ∧ q t ≤ a := by
  have hsub : Icc t₀ t ⊆ Ici 0 := fun s hs => ht₀.trans hs.1
  have hcont : ContinuousOn q (Icc t₀ t) := fun s hs =>
    ((hq s (hsub hs)).continuousWithinAt).mono hsub
  have hder : ∀ s ∈ Ico t₀ t, HasDerivWithinAt q (F (q s)) (Ici s) s := fun s hs =>
    (hq s (ht₀.trans hs.1)).mono fun r hr => ht₀.trans (hs.1.trans hr)
  have hup : ∀ c, a < c → c ≤ hi → q t ≤ c := fun c hac hchi =>
    image_le_of_deriv_right_lt_deriv_boundary (B := fun _ => c) (B' := fun _ => 0) hcont hder
      (h0.2.trans hac.le) (fun _ => hasDerivAt_const _ _)
      (fun s _ hs => by rw [hs]; exact hneg c ⟨hac, hchi⟩) ⟨ht, le_rfl⟩
  have hlow : ∀ c, lo ≤ c → c < a → c ≤ q t₀ → c ≤ q t := by
    intro c hloc hca hcq
    have h := image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -q s)
      (f' := fun s => -F (q s)) (B := fun _ => -c) (B' := fun _ => 0) hcont.neg
      (fun s hs => (hder s hs).neg) (neg_le_neg hcq) (fun _ => hasDerivAt_const _ _)
      (fun s _ hs => by
        have hqs : q s = c := neg_injective hs
        rw [hqs]
        linarith [hpos c ⟨hloc, hca⟩]) ⟨ht, le_rfl⟩
    exact neg_le_neg_iff.1 h
  have hlo_t : lo ≤ q t := hlow lo le_rfl hlo h0.1
  refine ⟨?_, le_of_forall_gt_imp_ge_of_dense fun c hc => ?_⟩
  · rcases h0.2.lt_or_eq with hlt | heq
    · exact hlow (q t₀) h0.1 hlt le_rfl
    · rw [heq]
      refine le_of_forall_lt fun c hc => ?_
      rcases lt_or_ge c lo with hclo | hclo
      · exact hclo.trans_le hlo_t
      · exact lt_of_lt_of_le (left_lt_add_div_two.2 hc)
          (hlow ((c + a) / 2) (by linarith) (add_div_two_lt_right.2 hc) (by linarith))
  · rcases le_or_gt c hi with hchi | hchi
    · exact hup c hc hchi
    · exact (hup hi hhi le_rfl).trans hchi.le

/-- A solution of `p' = F(p)` on `[0, ∞)` that starts in `[lo, a]` tends to `a`, when `F` is
continuous on `[lo, hi]`, positive on `[lo, a)` and negative on `(a, hi]`. -/
private theorem scalar_below_tendsto (hlo : lo < a) (hhi : a < hi)
    (hc : ContinuousOn F (Icc lo hi)) (hpos : ∀ y ∈ Ico lo a, 0 < F y)
    (hneg : ∀ y ∈ Ioc a hi, F y < 0) {q : ℝ → ℝ}
    (hq : IsIntegralCurveOn q (fun _ => F) (Ici 0)) (h0 : q 0 ∈ Icc lo a) :
    Tendsto q atTop (𝓝 a) := by
  have hb : ∀ t, 0 ≤ t → q 0 ≤ q t ∧ q t ≤ a := fun t ht =>
    scalar_below_bounds hlo hhi hpos hneg hq le_rfl h0 ht
  have hmono : ∀ t₁ t₂, 0 ≤ t₁ → t₁ ≤ t₂ → q t₁ ≤ q t₂ := fun t₁ t₂ h1 h12 =>
    (scalar_below_bounds hlo hhi hpos hneg hq h1 ⟨h0.1.trans (hb t₁ h1).1, (hb t₁ h1).2⟩ h12).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT0, hT⟩ : ∃ T, 0 ≤ T ∧ a - ε < q T := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    have hle : q 0 ≤ a - ε := hcon 0 le_rfl
    obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hle)
      (hc.mono (Icc_subset_Icc h0.1 (by linarith)))
    have hm : 0 < F y₀ := hpos y₀ ⟨h0.1.trans hy₀.1, by linarith [hy₀.2]⟩
    -- Along the solution `F` stays at least `F y₀ > 0`, so the solution grows at least linearly.
    have hgrow : ∀ T, 0 ≤ T → q 0 + F y₀ / 2 * T ≤ q T := by
      intro T hT
      have hcont : ContinuousOn q (Icc 0 T) := fun s hs =>
        ((hq s hs.1).continuousWithinAt).mono fun r hr => hr.1
      have h := image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -q s)
        (f' := fun s => -F (q s)) (B := fun s => -(q 0 + F y₀ / 2 * s)) (B' := fun _ => -(F y₀ / 2))
        hcont.neg (fun s hs => ((hq s hs.1).mono fun r hr => hs.1.trans hr).neg) (by simp)
        (fun s => by
          have hB := (((hasDerivAt_id' s).const_mul (F y₀ / 2)).const_add (q 0)).neg
          simp only [mul_one] at hB
          exact hB)
        (fun s hs _ => by
          have hqs : q s ∈ Icc (q 0) (a - ε) := ⟨(hb s hs.1).1, hcon s hs.1⟩
          have := isMinOn_iff.1 hmin (q s) hqs
          linarith) ⟨hT, le_rfl⟩
      linarith
    have h1 := hgrow (2 * (a - q 0) / F y₀ + 1) (by
      have : 0 ≤ a - q 0 := by linarith [hb 0 le_rfl]
      positivity)
    have h2 : q 0 + F y₀ / 2 * (2 * (a - q 0) / F y₀ + 1) = a + F y₀ / 2 := by
      field_simp
      ring
    have h3 := hcon (2 * (a - q 0) / F y₀ + 1) (by
      have : 0 ≤ a - q 0 := by linarith [hb 0 le_rfl]
      positivity)
    linarith
  refine ⟨T, fun t ht => ?_⟩
  have h1 := hmono T t hT0 ht
  have h2 := (hb t (hT0.trans ht)).2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Global stability from the sign of `F` on an interval.** If `F` is continuous on `[lo, hi]`,
vanishes at `a ∈ (lo, hi)`, and is positive on `[lo, a)` and negative on `(a, hi]`, then `a` is
globally asymptotically stable on `[lo, hi]` for `p' = F(p)`, with solutions taken on `[0, ∞)`. -/
private theorem scalar_isGloballyStable (hlo : lo < a) (hhi : a < hi)
    (hc : ContinuousOn F (Icc lo hi)) (hpos : ∀ y ∈ Ico lo a, 0 < F y)
    (hneg : ∀ y ∈ Ioc a hi, F y < 0) :
    IsGloballyStable (fun q => IsIntegralCurveOn q (fun _ => F) (Ici 0)) a (Icc lo hi) := by
  -- The reflected equation `p' = -F(-p)` turns solutions above `a` into solutions below `-a`.
  have hc' : ContinuousOn (fun y => -F (-y)) (Icc (-hi) (-lo)) :=
    (hc.comp continuous_neg.continuousOn fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩).neg
  have hpos' : ∀ y ∈ Ico (-hi) (-a), 0 < -F (-y) := fun y hy =>
    neg_pos.2 (hneg (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hneg' : ∀ y ∈ Ioc (-a) (-lo), -F (-y) < 0 := fun y hy =>
    neg_neg_iff_pos.2 (hpos (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
  have hrefl : ∀ q : ℝ → ℝ, IsIntegralCurveOn q (fun _ => F) (Ici 0) →
      IsIntegralCurveOn (fun t => -q t) (fun _ y => -F (-y)) (Ici 0) := fun q hq t ht => by
    simp only [neg_neg]
    exact (hq t ht).neg
  have above : ∀ q : ℝ → ℝ, IsIntegralCurveOn q (fun _ => F) (Ici 0) → q 0 ∈ Icc a hi →
      (∀ t, 0 ≤ t → a ≤ q t ∧ q t ≤ q 0) ∧ Tendsto q atTop (𝓝 a) := by
    intro q hq h0
    have h0' : -q 0 ∈ Icc (-hi) (-a) := ⟨by linarith [h0.2], by linarith [h0.1]⟩
    refine ⟨fun t ht => ?_, ?_⟩
    · have := scalar_below_bounds (by linarith) (by linarith) hpos' hneg' (hrefl q hq) le_rfl
        h0' ht
      exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · simpa only [neg_neg] using
        (scalar_below_tendsto (by linarith) (by linarith) hc' hpos' hneg' (hrefl q hq) h0').neg
  refine ⟨fun ε hε => ⟨ε, hε, fun q hq h0 hδ t ht => ?_⟩, fun q hq h0 => ?_⟩
  · rcases le_or_gt (q 0) a with hle | hgt
    · have := scalar_below_bounds hlo hhi hpos hneg hq le_rfl ⟨h0.1, hle⟩ ht
      rw [abs_lt] at hδ ⊢
      constructor <;> linarith [this.1, this.2]
    · have := (above q hq ⟨hgt.le, h0.2⟩).1 t ht
      rw [abs_lt] at hδ ⊢
      constructor <;> linarith [this.1, this.2]
  · rcases le_or_gt (q 0) a with hle | hgt
    · exact scalar_below_tendsto hlo hhi hc hpos hneg hq ⟨h0.1, hle⟩
    · exact (above q hq ⟨hgt.le, h0.2⟩).2

end ScalarSign

section FastAttachment

/-- **Attachment and detachment term of the free-fraction dynamics.** For a specific attachment rate
$\alpha : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ of free biomass, a specific detachment rate
$\beta : \mathbb{R} \to \mathbb{R}$ of aggregated biomass, a total biomass $x$ and a free
(planktonic) fraction $p$ of it, so that the free and aggregated biomasses are $u = px$ and
$v = (1 - p)x$,
$$
g(x, p) = -\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p).
$$

Source: introduced here, for the function $g$ of [A. Rapaport, *Properties of the chemostat model
with aggregated biomass* (§4, p. 10) (not read; unverified)][rapaport2018aggregated], which uses it
there for $x > 0$ and $p \in [0, 1]$, with attachment and detachment rates $\alpha$ and $\beta$ that
satisfy its Assumptions 2.1. -/
def aggregatedFractionRate (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (x p : ℝ) : ℝ :=
  -(α (p * x) ((1 - p) * x) * p) + β ((1 - p) * x) * (1 - p)

/-- **Free fraction on the slow manifold.** For a specific attachment rate $\alpha$ of free biomass,
a specific detachment rate $\beta$ of aggregated biomass and a total biomass $x$, put
$g(x, p) = -\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p)$ for fractions $p$. Then $\bar p(x)$
is a fraction $p \in (0, 1)$ with $g(x, p) = 0$, chosen by Hilbert's choice operator, when such a
fraction exists, and an unspecified real number otherwise.

Source: introduced here, for the function $\bar p$ of [A. Rapaport, *Properties of the chemostat
model with aggregated biomass* (Proposition 4.1, p. 11) (not read;
unverified)][rapaport2018aggregated], which is defined there for $x > 0$, under its Assumptions 2.1,
as the zero of $g(x, \cdot)$ in $[0, 1]$. -/
noncomputable def aggregatedFreeFraction (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (x : ℝ) : ℝ :=
  Classical.epsilon fun p => p ∈ Ioo (0 : ℝ) 1 ∧ aggregatedFractionRate α β x p = 0

/-- **Density-dependent growth rate of the total biomass.** For growth rates
$\mu_u, \mu_v : \mathbb{R} \to \mathbb{R}$ of planktonic and aggregated biomass, a specific
attachment rate $\alpha$ of free biomass, a specific detachment rate $\beta$ of aggregated biomass,
a substrate concentration $s$ and a total biomass $x$,
$$
\mu(s, x) = \bar p(x)\,\mu_u(s) + (1 - \bar p(x))\,\mu_v(s),
$$
where $\bar p(x)$ is a fraction $p \in (0, 1)$ with
$-\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p) = 0$, chosen by Hilbert's choice operator when
one exists and an unspecified real number otherwise.

Source: introduced here, for the growth rate $\mu(s, x)$ of [A. Rapaport, *Properties of the
chemostat model with aggregated biomass* (§4, pp. 10–11) (not read;
unverified)][rapaport2018aggregated], which is defined there through the function $\bar p$ of its
Proposition 4.1 (p. 11), under its Assumptions 2.1, in its §4, where both forms of biomass are
removed at the dilution rate of the vessel. -/
noncomputable def aggregatedGrowth (μu μv : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (s x : ℝ) : ℝ :=
  aggregatedFreeFraction α β x * μu s + (1 - aggregatedFreeFraction α β x) * μv s

/-- **Density-dependent removal rate of the total biomass.** For removal rates $D_u$, $D_v$ of
planktonic and aggregated biomass, a specific attachment rate $\alpha$ of free biomass, a specific
detachment rate $\beta$ of aggregated biomass and a total biomass $x$,
$$
d(x) = \bar p(x)\,D_u + (1 - \bar p(x))\,D_v,
$$
where $\bar p(x)$ is a fraction $p \in (0, 1)$ with
$-\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p) = 0$, chosen by Hilbert's choice operator when
one exists and an unspecified real number otherwise.

Source: introduced here, for the removal rate $d$ of [A. Rapaport, *Properties of the chemostat
model with aggregated biomass* (§5, p. 14) (not read; unverified)][rapaport2018aggregated], which is
defined there for $D_v < D_u \le D$, where $D$ is the dilution rate of the vessel, under its
Assumptions 2.1. -/
noncomputable def aggregatedRemoval (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (Du Dv x : ℝ) : ℝ :=
  aggregatedFreeFraction α β x * Du + (1 - aggregatedFreeFraction α β x) * Dv

/-- **Reduced chemostat with density-dependent growth and removal.** For a state $z$ with substrate
concentration $s = z_0$ and total biomass $x = z_1$, growth rates $\mu_u$, $\mu_v$ of the planktonic
and the aggregated biomass, with respective removal rates $D_u$, $D_v$, a specific attachment rate
$\alpha$ of free biomass, a specific detachment rate $\beta$ of aggregated biomass, a dilution rate
$D$ and an input substrate concentration $S_{in}$, the vector field at $z$ is
$$
\bigl(D(S_{in} - s) - \mu(s, x)\,x,\; \mu(s, x)\,x - d(x)\,x\bigr),
$$
where $\mu(s, x) = \bar p(x)\,\mu_u(s) + (1 - \bar p(x))\,\mu_v(s)$,
$d(x) = \bar p(x)\,D_u + (1 - \bar p(x))\,D_v$, and $\bar p(x)$ is a fraction $p \in (0, 1)$ with
$-\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p) = 0$, chosen by Hilbert's choice operator when
one exists and an unspecified real number otherwise.

Source: introduced here, for the reduced model (5.1) of [A. Rapaport, *Properties of the chemostat
model with aggregated biomass* (§5, p. 14) (not read; unverified)][rapaport2018aggregated], written
there for $D_v < D_u \le D$ under its Assumptions 2.1, and for the model (4.4) of its §4 (p. 11),
written there for $D = D_u = D_v$. -/
noncomputable def aggregatedReducedField (μu μv : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ)
    (D Sin Du Dv : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![D * (Sin - z 0) - aggregatedGrowth μu μv α β (z 0) (z 1) * z 1,
    aggregatedGrowth μu μv α β (z 0) (z 1) * z 1 - aggregatedRemoval α β Du Dv (z 1) * z 1]

-- Unfolding lemmas for the definitions above, for use outside this module.
theorem aggregatedFractionRate_def (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (x p : ℝ) :
    aggregatedFractionRate α β x p =
      -(α (p * x) ((1 - p) * x) * p) + β ((1 - p) * x) * (1 - p) := by
  unfold aggregatedFractionRate
  rfl

theorem aggregatedFreeFraction_def (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (x : ℝ) :
    aggregatedFreeFraction α β x =
      Classical.epsilon fun p => p ∈ Ioo 0 1 ∧ aggregatedFractionRate α β x p = 0 := by
  unfold aggregatedFreeFraction
  rfl

theorem aggregatedGrowth_def (μu μv : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (s x : ℝ) :
    aggregatedGrowth μu μv α β s x =
      aggregatedFreeFraction α β x * μu s + (1 - aggregatedFreeFraction α β x) * μv s := by
  unfold aggregatedGrowth
  rfl

theorem aggregatedRemoval_def (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) (Du Dv x : ℝ) :
    aggregatedRemoval α β Du Dv x =
      aggregatedFreeFraction α β x * Du + (1 - aggregatedFreeFraction α β x) * Dv := by
  unfold aggregatedRemoval
  rfl

theorem aggregatedReducedField_apply_zero (μu μv : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ)
    (D Sin Du Dv : ℝ) (z : Fin 2 → ℝ) :
    aggregatedReducedField μu μv α β D Sin Du Dv z 0 =
      D * (Sin - z 0) - aggregatedGrowth μu μv α β (z 0) (z 1) * z 1 := by
  simp [aggregatedReducedField]

theorem aggregatedReducedField_apply_one (μu μv : ℝ → ℝ) (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ)
    (D Sin Du Dv : ℝ) (z : Fin 2 → ℝ) :
    aggregatedReducedField μu μv α β D Sin Du Dv z 1 =
      aggregatedGrowth μu μv α β (z 0) (z 1) * z 1 -
        aggregatedRemoval α β Du Dv (z 1) * z 1 := by
  simp [aggregatedReducedField]

variable {α : ℝ → ℝ → ℝ} {β : ℝ → ℝ}

/-- The assumptions on the attachment and detachment rates used in this section. -/
private structure FastHyp (α : ℝ → ℝ → ℝ) (β : ℝ → ℝ) : Prop where
  cont_flux : ContinuousOn (fun q : ℝ × ℝ => α q.1 q.2 * q.1) (Ici 0 ×ˢ Ici 0)
  diff_α : DifferentiableOn ℝ (Function.uncurry α) (Ioi 0 ×ˢ Ioi 0)
  α_pos : ∀ u, 0 < u → 0 < α u 0
  α_strictMono : ∀ v, 0 ≤ v → StrictMonoOn (fun u => α u v) (Ici 0)
  α_mono : ∀ u, 0 ≤ u → MonotoneOn (α u) (Ici 0)
  partial_le : ∀ u v, 0 < u → 0 < v → deriv (α u) v ≤ deriv (fun u' => α u' v) u
  β_anti : AntitoneOn β (Ici 0)
  β_pos : ∀ v, 0 < v → 0 < β v
  βv_mono : MonotoneOn (fun v => β v * v) (Ici 0)

/-- The attachment rate along the segment `p ↦ (p x, (1 - p) x)` has derivative `x (∂α/∂u - ∂α/∂v)`.
-/
private theorem hasDerivAt_attach {x p : ℝ}
    (hd : DifferentiableAt ℝ (Function.uncurry α) (p * x, (1 - p) * x)) :
    HasDerivAt (fun q => α (q * x) ((1 - q) * x))
      (x * deriv (fun u => α u ((1 - p) * x)) (p * x) - x * deriv (α (p * x)) ((1 - p) * x))
      p := by
  have hc : HasDerivAt (fun q : ℝ => (q * x, (1 - q) * x)) ((x, -x) : ℝ × ℝ) p := by
    have h1 : HasDerivAt (fun q : ℝ => q * x) x p := by
      simpa using (hasDerivAt_id p).mul_const x
    have h2 : HasDerivAt (fun q : ℝ => (1 - q) * x) (-x) p := by
      simpa using ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul_const x
    exact h1.prodMk h2
  have hsplit : fderiv ℝ (Function.uncurry α) (p * x, (1 - p) * x) (x, -x) =
      fderiv ℝ (fun u => α u ((1 - p) * x)) (p * x) x +
        fderiv ℝ (α (p * x)) ((1 - p) * x) (-x) :=
    fderiv_uncurry α _ _ hd
  refine (hd.hasFDerivAt.comp_hasDerivAt p hc).congr_deriv ?_
  rw [hsplit, fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul]
  ring

/-- On `[0, 1]` the attachment term `α(p x, (1 - p) x) p` is continuous in `p`. -/
private theorem attachTerm_continuousOn (h : FastHyp α β) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun q => α (q * x) ((1 - q) * x) * q) (Icc 0 1) := by
  have h1 : ContinuousOn (fun q : ℝ => α (q * x) ((1 - q) * x) * (q * x)) (Icc 0 1) :=
    h.cont_flux.comp (by fun_prop : Continuous fun q : ℝ => (q * x, (1 - q) * x)).continuousOn
      fun q hq => ⟨mul_nonneg hq.1 hx.le, mul_nonneg (by linarith [hq.2]) hx.le⟩
  refine (h1.div_const x).congr fun q _ => ?_
  simp only
  rw [← mul_assoc, mul_div_assoc, div_self hx.ne', mul_one]

/-- `α` is differentiable at the interior points of the segment `p ↦ (p x, (1 - p) x)`. -/
private theorem attach_differentiableAt (h : FastHyp α β) {x q : ℝ} (hx : 0 < x)
    (hq : q ∈ Ioo 0 1) : DifferentiableAt ℝ (Function.uncurry α) (q * x, (1 - q) * x) :=
  h.diff_α.differentiableAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
    ⟨mul_pos hq.1 hx, mul_pos (by linarith [hq.2]) hx⟩)

/-- The attachment rate is positive when some free biomass is present. -/
private theorem attach_pos (h : FastHyp α β) {x p : ℝ} (hx : 0 < x) (hp : p ∈ Ioc 0 1) :
    0 < α (p * x) ((1 - p) * x) :=
  (h.α_pos _ (mul_pos hp.1 hx)).trans_le (h.α_mono _ (mul_pos hp.1 hx).le le_rfl
    (mul_nonneg (by linarith [hp.2]) hx.le) (mul_nonneg (by linarith [hp.2]) hx.le))

/-- On `[0, 1]` the attachment term `α(p x, (1 - p) x) p` is strictly increasing in `p`. -/
private theorem attachTerm_strictMonoOn (h : FastHyp α β) {x : ℝ} (hx : 0 < x) :
    StrictMonoOn (fun q => α (q * x) ((1 - q) * x) * q) (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) (attachTerm_continuousOn h hx)
  intro q hq
  rw [interior_Icc] at hq
  have hd : HasDerivAt (fun q => α (q * x) ((1 - q) * x) * q)
      ((x * deriv (fun u => α u ((1 - q) * x)) (q * x) - x * deriv (α (q * x)) ((1 - q) * x)) * q +
        α (q * x) ((1 - q) * x) * 1) q :=
    (hasDerivAt_attach (attach_differentiableAt h hx hq)).mul (hasDerivAt_id' q)
  rw [hd.deriv]
  have hA := attach_pos h hx ⟨hq.1, hq.2.le⟩
  have hD : 0 ≤ x * deriv (fun u => α u ((1 - q) * x)) (q * x) -
      x * deriv (α (q * x)) ((1 - q) * x) :=
    sub_nonneg.2 (mul_le_mul_of_nonneg_left (h.partial_le _ _ (mul_pos hq.1 hx)
      (mul_pos (by linarith [hq.2]) hx)) hx.le)
  nlinarith [mul_nonneg hD hq.1.le]

/-- On `[0, 1]` the detachment term `β((1 - p) x) (1 - p)` is nonincreasing in `p`. -/
private theorem detach_antitoneOn (h : FastHyp α β) {x : ℝ} (hx : 0 < x) :
    AntitoneOn (fun q => β ((1 - q) * x) * (1 - q)) (Icc 0 1) := by
  intro p hp q hq hpq
  have h1 := h.βv_mono (show (0 : ℝ) ≤ (1 - q) * x from mul_nonneg (by linarith [hq.2]) hx.le)
    (show (0 : ℝ) ≤ (1 - p) * x from mul_nonneg (by linarith [hp.2]) hx.le)
    (show (1 - q) * x ≤ (1 - p) * x by nlinarith)
  have h2 : β ((1 - q) * x) * (1 - q) * x ≤ β ((1 - p) * x) * (1 - p) * x := by
    simp only at h1
    linarith [h1]
  exact le_of_mul_le_mul_right h2 hx

/-- On `[0, ∞)` the map `w ↦ β(w) w` is Lipschitz with constant `β(0)`. -/
private theorem detach_lipschitzOnWith (h : FastHyp α β) :
    LipschitzOnWith (Real.toNNReal (β 0)) (fun w => β w * w) (Ici 0) := by
  have hβ0 : 0 ≤ β 0 :=
    (h.β_pos 1 one_pos).le.trans (h.β_anti (mem_Ici.2 le_rfl) (mem_Ici.2 zero_le_one) zero_le_one)
  refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ => ?_
  rw [Real.coe_toNNReal _ hβ0, Real.dist_eq, Real.dist_eq]
  wlog h12 : w₁ ≤ w₂ generalizing w₁ w₂
  · rw [abs_sub_comm, abs_sub_comm w₁]
    exact this w₂ hw₂ w₁ hw₁ (le_of_not_ge h12)
  have hmono : β w₁ * w₁ ≤ β w₂ * w₂ := h.βv_mono hw₁ hw₂ h12
  have hanti : β w₂ ≤ β w₁ := h.β_anti hw₁ hw₂ h12
  have hb2 : β w₂ ≤ β 0 := h.β_anti (mem_Ici.2 le_rfl) hw₂ (mem_Ici.1 hw₂)
  have hw₁' : 0 ≤ w₁ := mem_Ici.1 hw₁
  rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hanti hw₁', mul_le_mul_of_nonneg_right hb2
    (sub_nonneg.2 h12)]

private theorem fractionRate_continuousOn (h : FastHyp α β) {x : ℝ} (hx : 0 < x) :
    ContinuousOn (aggregatedFractionRate α β x) (Icc 0 1) := by
  have hB : ContinuousOn (fun q : ℝ => β ((1 - q) * x) * (1 - q)) (Icc 0 1) := by
    have h1 : ContinuousOn (fun q : ℝ => β ((1 - q) * x) * ((1 - q) * x)) (Icc 0 1) :=
      (detach_lipschitzOnWith h).continuousOn.comp
        (by fun_prop : Continuous fun q : ℝ => (1 - q) * x).continuousOn
        fun q hq => mem_Ici.2 (mul_nonneg (by linarith [hq.2]) hx.le)
    refine (h1.div_const x).congr fun q _ => ?_
    simp only
    rw [mul_div_assoc, mul_div_cancel_right₀ _ hx.ne']
  exact (attachTerm_continuousOn h hx).neg.add hB

/-- On `[0, 1]` the rate `g(x, ·)` is strictly decreasing. -/
private theorem fractionRate_strictAntiOn (h : FastHyp α β) {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (aggregatedFractionRate α β x) (Icc 0 1) := by
  intro p hp q hq hpq
  have hmul := attachTerm_strictMonoOn h hx hp hq hpq
  have hB := detach_antitoneOn h hx hp hq hpq.le
  simp only at hmul hB
  simp only [aggregatedFractionRate]
  linarith

/-- For `x > 0` the rate `g(x, ·)` has a root in `(0, 1)`. -/
private theorem exists_fractionRate_root (h : FastHyp α β) {x : ℝ} (hx : 0 < x) :
    ∃ p, p ∈ Ioo (0 : ℝ) 1 ∧ aggregatedFractionRate α β x p = 0 := by
  have h0 : 0 < aggregatedFractionRate α β x 0 := by
    simpa [aggregatedFractionRate] using h.β_pos x hx
  have h1 : aggregatedFractionRate α β x 1 < 0 := by
    simpa [aggregatedFractionRate] using h.α_pos x hx
  obtain ⟨p, hp, hgp⟩ := intermediate_value_Icc' zero_le_one
    (fractionRate_continuousOn h hx)
    (show (0 : ℝ) ∈ Icc (aggregatedFractionRate α β x 1) (aggregatedFractionRate α β x 0) from
      ⟨h1.le, h0.le⟩)
  refine ⟨p, ⟨lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2 ?_⟩, hgp⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

private theorem freeFraction_spec (h : FastHyp α β) {x : ℝ} (hx : 0 < x) :
    aggregatedFreeFraction α β x ∈ Ioo 0 1 ∧
      aggregatedFractionRate α β x (aggregatedFreeFraction α β x) = 0 :=
  Classical.epsilon_spec (exists_fractionRate_root h hx)

private theorem eq_freeFraction (h : FastHyp α β) {x p : ℝ} (hx : 0 < x) (hp : p ∈ Icc 0 1)
    (hg : aggregatedFractionRate α β x p = 0) : p = aggregatedFreeFraction α β x :=
  (fractionRate_strictAntiOn h hx).injOn hp (Ioo_subset_Icc_self (freeFraction_spec h hx).1)
    (hg.trans (freeFraction_spec h hx).2.symm)

/-- For a fixed fraction `p ∈ (0, 1)`, the rate `g(·, p)` is strictly decreasing. -/
private theorem fractionRate_lt_of_lt (h : FastHyp α β) {p x₁ x₂ : ℝ} (hp : p ∈ Ioo 0 1)
    (hx₁ : 0 < x₁) (hlt : x₁ < x₂) :
    aggregatedFractionRate α β x₂ p < aggregatedFractionRate α β x₁ p := by
  have hq : 0 < 1 - p := by linarith [hp.2]
  have h1 : α (p * x₁) ((1 - p) * x₁) < α (p * x₂) ((1 - p) * x₁) :=
    h.α_strictMono _ (mul_nonneg hq.le hx₁.le) (mul_pos hp.1 hx₁).le
      (mul_pos hp.1 (hx₁.trans hlt)).le (mul_lt_mul_of_pos_left hlt hp.1)
  have h2 : α (p * x₂) ((1 - p) * x₁) ≤ α (p * x₂) ((1 - p) * x₂) :=
    h.α_mono _ (mul_pos hp.1 (hx₁.trans hlt)).le (mul_nonneg hq.le hx₁.le)
      (mul_nonneg hq.le (hx₁.trans hlt).le) (mul_le_mul_of_nonneg_left hlt.le hq.le)
  have h3 : β ((1 - p) * x₂) ≤ β ((1 - p) * x₁) :=
    h.β_anti (mul_nonneg hq.le hx₁.le) (mul_nonneg hq.le (hx₁.trans hlt).le)
      (mul_le_mul_of_nonneg_left hlt.le hq.le)
  simp only [aggregatedFractionRate]
  nlinarith [mul_lt_mul_of_pos_right (h1.trans_le h2) hp.1, mul_le_mul_of_nonneg_right h3 hq.le]

private theorem freeFraction_strictAntiOn (h : FastHyp α β) :
    StrictAntiOn (aggregatedFreeFraction α β) (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  obtain ⟨hp₁, hg₁⟩ := freeFraction_spec h hx₁
  obtain ⟨hp₂, hg₂⟩ := freeFraction_spec h hx₂
  refine lt_of_not_ge fun hle => ?_
  have h1 : aggregatedFractionRate α β x₂ (aggregatedFreeFraction α β x₂) ≤
      aggregatedFractionRate α β x₂ (aggregatedFreeFraction α β x₁) :=
    (fractionRate_strictAntiOn h hx₂).antitoneOn (Ioo_subset_Icc_self hp₁)
      (Ioo_subset_Icc_self hp₂) hle
  have h2 := fractionRate_lt_of_lt h hp₁ hx₁ hlt
  linarith

/-- At its root in `(0, 1)` the rate `g(x, ·)` has a negative derivative. -/
private theorem hasDerivAt_fractionRate (h : FastHyp α β)
    (hβ : ContDiffOn ℝ 1 β (Ioi 0)) {x p : ℝ} (hx : 0 < x) (hp : p ∈ Ioo 0 1) :
    ∃ d < 0, HasDerivAt (aggregatedFractionRate α β x) d p := by
  have hA := hasDerivAt_attach (attach_differentiableAt h hx hp)
  have hA'0 : 0 ≤ x * deriv (fun u => α u ((1 - p) * x)) (p * x) -
      x * deriv (α (p * x)) ((1 - p) * x) :=
    sub_nonneg.2 (mul_le_mul_of_nonneg_left (h.partial_le _ _ (mul_pos hp.1 hx)
      (mul_pos (by linarith [hp.2]) hx)) hx.le)
  have hw : 0 < (1 - p) * x := mul_pos (by linarith [hp.2]) hx
  have hβd : HasDerivAt β (deriv β ((1 - p) * x)) ((1 - p) * x) :=
    ((hβ.contDiffAt (Ioi_mem_nhds hw)).differentiableAt one_ne_zero).hasDerivAt
  have hΦ0 : 0 ≤ deriv β ((1 - p) * x) * ((1 - p) * x) + β ((1 - p) * x) * 1 :=
    ((hβd.mul (hasDerivAt_id _)).hasDerivWithinAt).nonneg_of_monotoneOn
      (uniqueDiffOn_Ici 0 _ hw.le).accPt h.βv_mono
  have hlin : HasDerivAt (fun q : ℝ => (1 - q) * x) (-x) p := by
    simpa using ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).mul_const x
  have hB := (hβd.comp p hlin).mul ((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p))
  have hg := ((hA.mul (hasDerivAt_id p)).neg).add hB
  refine ⟨_, ?_, hg⟩
  have hApos := attach_pos h hx ⟨hp.1, hp.2.le⟩
  simp only [Pi.sub_apply, id_eq, Function.comp_apply, zero_sub, mul_one, mul_neg,
    neg_mul] at hΦ0 ⊢
  nlinarith [mul_nonneg hA'0 hp.1.le]

private theorem freeFraction_contDiffAt (h : FastHyp α β)
    (hα : ContDiffOn ℝ 1 (Function.uncurry α) (Ioi 0 ×ˢ Ioi 0))
    (hβ : ContDiffOn ℝ 1 β (Ioi 0)) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ContDiffAt ℝ 1 (aggregatedFreeFraction α β) x₀ := by
  obtain ⟨hp₀, hg₀⟩ := freeFraction_spec h hx₀
  set p₀ := aggregatedFreeFraction α β x₀
  set G : ℝ × ℝ → ℝ := fun q => aggregatedFractionRate α β q.1 q.2 with hGdef
  have hu₀ : 0 < p₀ * x₀ := mul_pos hp₀.1 hx₀
  have hv₀ : 0 < (1 - p₀) * x₀ := mul_pos (by linarith [hp₀.2]) hx₀
  -- `G` is `C¹` near `(x₀, p₀)`, where the segment point lies in the open quadrant.
  have cdf : ContDiffAt ℝ 1 G (x₀, p₀) := by
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => α (q.2 * q.1) ((1 - q.2) * q.1)) (x₀, p₀) :=
      (hα.contDiffAt ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds
        (show (p₀ * x₀, (1 - p₀) * x₀) ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) from ⟨hu₀, hv₀⟩))).comp
        (f := fun q : ℝ × ℝ => (q.2 * q.1, (1 - q.2) * q.1)) (x₀, p₀)
        (by fun_prop : ContDiff ℝ 1 fun q : ℝ × ℝ => (q.2 * q.1, (1 - q.2) * q.1)).contDiffAt
    have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => β ((1 - q.2) * q.1)) (x₀, p₀) :=
      (hβ.contDiffAt (Ioi_mem_nhds hv₀)).comp (x₀, p₀)
        (by fun_prop : ContDiff ℝ 1 fun q : ℝ × ℝ => (1 - q.2) * q.1).contDiffAt
    exact ((h1.mul contDiffAt_snd).neg).add (h2.mul (contDiffAt_const.sub contDiffAt_snd))
  obtain ⟨d, hd, hgd⟩ := hasDerivAt_fractionRate h hβ hx₀ hp₀
  have hG1 : fderiv ℝ G (x₀, p₀) (0, 1) = d := by
    have h1 : HasFDerivAt G (fderiv ℝ G (x₀, p₀)) (x₀, p₀) :=
      (cdf.differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasDerivAt (fun q => G (x₀, q)) (fderiv ℝ G (x₀, p₀) (0, 1)) p₀ :=
      h1.comp_hasDerivAt p₀ ((hasDerivAt_const p₀ x₀).prodMk (hasDerivAt_id p₀))
    exact h2.unique hgd
  have hGc : ∀ c : ℝ, fderiv ℝ G (x₀, p₀) (0, c) = c * d := fun c => by
    rw [show ((0 : ℝ), c) = c • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_smul, hG1, smul_eq_mul]
  have if₂ : (fderiv ℝ G (x₀, p₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := d⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
    · refine ContinuousLinearMap.ext_ring ?_
      simp [hGc, hd.ne]
    · refine ContinuousLinearMap.ext_ring ?_
      simp [hGc, hd.ne]
  -- The implicit function theorem at the root, where `∂g/∂p ≠ 0`.
  have hψ := cdf.contDiffAt_implicitFunction one_ne_zero if₂
  have hψ0 := cdf.implicitFunction_apply_self one_ne_zero if₂
  have hψeq := cdf.eventually_apply_implicitFunction one_ne_zero if₂
  have hmem : ∀ᶠ x in 𝓝 x₀, cdf.implicitFunction one_ne_zero if₂ x ∈ Ioo 0 1 :=
    hψ.continuousAt.eventually_mem (by rw [hψ0]; exact isOpen_Ioo.mem_nhds hp₀)
  refine hψ.congr_of_eventuallyEq ?_
  filter_upwards [hψeq, hmem, Ioi_mem_nhds hx₀] with x hx1 hx2 hx3
  exact (eq_freeFraction h hx3 (Ioo_subset_Icc_self hx2) (hx1.trans hg₀)).symm

private theorem freeFraction_isGloballyStable (h : FastHyp α β) {x ε : ℝ} (hx : 0 < x)
    (hε : 0 < ε) :
    IsGloballyStable
      (fun q => IsIntegralCurveOn q (fun _ p => aggregatedFractionRate α β x p / ε) (Ici 0))
      (aggregatedFreeFraction α β x) (Icc 0 1) := by
  obtain ⟨hp, hg⟩ := freeFraction_spec h hx
  have hanti := fractionRate_strictAntiOn h hx
  -- On `[0, 1]` the rate is positive below `p̄(x)` and negative above it.
  refine scalar_isGloballyStable (F := fun p => aggregatedFractionRate α β x p / ε) hp.1 hp.2
    ((fractionRate_continuousOn h hx).div_const ε) (fun y hy => ?_) (fun y hy => ?_)
  · have := hanti ⟨hy.1, (hy.2.trans hp.2).le⟩ (Ioo_subset_Icc_self hp) hy.2
    rw [hg] at this
    exact div_pos this hε
  · have := hanti (Ioo_subset_Icc_self hp) ⟨(hp.1.trans hy.1).le, hy.2⟩ hy.1
    rw [hg] at this
    exact div_neg_of_neg_of_pos this hε

/-- **The slow manifold of fast attachment and detachment.** Let
$\alpha : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, the specific attachment rate of free
biomass, be differentiable, as a function of $(u, v)$, on $(0, \infty)^2$, with attachment flux
$(u, v) \mapsto \alpha(u, v)\,u$ continuous on $[0, \infty)^2$, let
$\beta : \mathbb{R} \to \mathbb{R}$ be the specific detachment rate of aggregated biomass, and
assume, for $u, v \ge 0$:

* $\alpha(u, 0) > 0$ when $u > 0$;
* $u \mapsto \alpha(u, v)$ is strictly increasing and $v \mapsto \alpha(u, v)$ is nondecreasing on
  $[0, \infty)$;
* $\partial\alpha/\partial v\,(u, v) \le \partial\alpha/\partial u\,(u, v)$ when $u, v > 0$;
* $\beta$ is nonincreasing on $[0, \infty)$ and $\beta(v) > 0$ when $v > 0$;
* $v \mapsto \beta(v)\,v$ is nondecreasing on $[0, \infty)$.

For a total biomass $x$ and a free (planktonic) fraction $p$ of it, put
$g(x, p) = -\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p)$, and let $\bar p(x)$ be a fraction
$p \in (0, 1)$ with $g(x, p) = 0$, chosen by Hilbert's choice operator when one exists and an
unspecified real number otherwise. Then:

* for every $x > 0$, $\bar p(x) \in (0, 1)$, $g(x, \bar p(x)) = 0$, and $\bar p(x)$ is the only
  $p \in [0, 1]$ with $g(x, p) = 0$;
* $\bar p$ is strictly decreasing on $(0, \infty)$;
* for every $x > 0$ and every $\varepsilon > 0$, the fast equation $\dot p = g(x, p)/\varepsilon$,
  with solutions taken on $[0, \infty)$ and a one-sided derivative at $0$, has $\bar p(x)$ as a
  globally asymptotically stable equilibrium on $[0, 1]$: for every $\eta > 0$ there is $\delta > 0$
  such that every solution with $p(0) \in [0, 1]$ and $|p(0) - \bar p(x)| < \delta$ satisfies
  $|p(t) - \bar p(x)| < \eta$ for all $t \ge 0$, and every solution with $p(0) \in [0, 1]$ tends to
  $\bar p(x)$ as $t \to \infty$.

Source: [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (Proposition 4.1,
p. 11, with its proof, pp. 11–12, for the fast equation (4.3), p. 11) (not read;
unverified)][rapaport2018aggregated], which states it there under its Assumptions 2.1 (p. 4):
$\alpha$ increasing in $u$ and $v$ with $\partial\alpha/\partial u \ge \partial\alpha/\partial v$ at
every point and $\alpha(u, 0) > 0$ for $u > 0$, and $\beta$ decreasing with $\beta(v) > 0$ for
$v > 0$ and $v \mapsto \beta(v)\,v$ increasing, without stating the regularity of $\alpha$ and
$\beta$. The source's "increasing" for $\alpha$ is read here as strictly increasing in $u$ and
nondecreasing in $v$, the attachment flux, through which alone $\alpha$ enters $g(x, \cdot)$ for
$x > 0$, is taken continuous on $[0, \infty)^2$ so that $g(x, \cdot)$ is continuous on $[0, 1]$ for
$x > 0$, and $\alpha$ is taken differentiable on $(0, \infty)^2$, where its partial derivatives
appear in the hypotheses. -/
theorem aggregatedFreeFraction_slow_manifold
    (hflux : ContinuousOn (fun q : ℝ × ℝ => α q.1 q.2 * q.1) (Ici 0 ×ˢ Ici 0))
    (hαd : DifferentiableOn ℝ (Function.uncurry α) (Ioi 0 ×ˢ Ioi 0))
    (hα0 : ∀ u, 0 < u → 0 < α u 0)
    (hαu : ∀ v, 0 ≤ v → StrictMonoOn (fun u => α u v) (Ici 0))
    (hαv : ∀ u, 0 ≤ u → MonotoneOn (α u) (Ici 0))
    (hαuv : ∀ u v, 0 < u → 0 < v → deriv (α u) v ≤ deriv (fun u' => α u' v) u)
    (hβanti : AntitoneOn β (Ici 0)) (hβ0 : ∀ v, 0 < v → 0 < β v)
    (hβv : MonotoneOn (fun v => β v * v) (Ici 0)) :
    (∀ x, 0 < x → aggregatedFreeFraction α β x ∈ Ioo 0 1 ∧
      aggregatedFractionRate α β x (aggregatedFreeFraction α β x) = 0 ∧
      ∀ p ∈ Icc (0 : ℝ) 1, aggregatedFractionRate α β x p = 0 →
        p = aggregatedFreeFraction α β x) ∧
    StrictAntiOn (aggregatedFreeFraction α β) (Ioi 0) ∧
    ∀ x, 0 < x → ∀ ε, 0 < ε → IsGloballyStable
      (fun q => IsIntegralCurveOn q (fun _ p => aggregatedFractionRate α β x p / ε) (Ici 0))
      (aggregatedFreeFraction α β x) (Icc 0 1) := by
  have h : FastHyp α β := ⟨hflux, hαd, hα0, hαu, hαv, hαuv, hβanti, hβ0, hβv⟩
  exact ⟨fun x hx => ⟨(freeFraction_spec h hx).1, (freeFraction_spec h hx).2,
      fun p hp hg => eq_freeFraction h hx hp hg⟩,
    freeFraction_strictAntiOn h,
    fun x hx ε hε => freeFraction_isGloballyStable h hx hε⟩

/-- **The free fraction is continuously differentiable for continuously differentiable rates.** Let
$\alpha : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, the specific attachment rate of free
biomass, be continuously differentiable, as a function of $(u, v)$, on $(0, \infty)^2$, with
attachment flux $(u, v) \mapsto \alpha(u, v)\,u$ continuous on $[0, \infty)^2$, let
$\beta : \mathbb{R} \to \mathbb{R}$, the specific detachment rate of aggregated biomass, be
continuously differentiable on $(0, \infty)$, and assume, for $u, v \ge 0$:

* $\alpha(u, 0) > 0$ when $u > 0$;
* $u \mapsto \alpha(u, v)$ is strictly increasing and $v \mapsto \alpha(u, v)$ is nondecreasing on
  $[0, \infty)$;
* $\partial\alpha/\partial v\,(u, v) \le \partial\alpha/\partial u\,(u, v)$ when $u, v > 0$;
* $\beta$ is nonincreasing on $[0, \infty)$ and $\beta(v) > 0$ when $v > 0$;
* $v \mapsto \beta(v)\,v$ is nondecreasing on $[0, \infty)$.

For a total biomass $x$ and a free (planktonic) fraction $p$ of it, put
$g(x, p) = -\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p)$, and let $\bar p(x)$ be a fraction
$p \in (0, 1)$ with $g(x, p) = 0$, chosen by Hilbert's choice operator when one exists and an
unspecified real number otherwise. Then $\bar p$ is continuously differentiable on $(0, \infty)$.

Source: [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (Proposition 4.1,
p. 11, with its proof, pp. 11–12) (not read; unverified)][rapaport2018aggregated], which states it
there under its Assumptions 2.1 (p. 4): $\alpha$ increasing in $u$ and $v$ with
$\partial\alpha/\partial u \ge \partial\alpha/\partial v$ at every point and $\alpha(u, 0) > 0$ for
$u > 0$, and $\beta$ decreasing with $\beta(v) > 0$ for $v > 0$ and $v \mapsto \beta(v)\,v$
increasing, without stating the regularity of $\alpha$ and $\beta$. The source's "increasing" for
$\alpha$ is read here as strictly increasing in $u$ and nondecreasing in $v$, $\alpha$ and $\beta$
are taken continuously differentiable on $(0, \infty)^2$ and on $(0, \infty)$, where they are the
attachment flux divided by $u$ and the detachment flux $v \mapsto \beta(v)\,v$ divided by $v$, so
that $\bar p$ is continuously differentiable on $(0, \infty)$, and the attachment flux is taken
continuous on $[0, \infty)^2$ so that $g(x, \cdot)$ is continuous on $[0, 1]$ for $x > 0$. -/
theorem aggregatedFreeFraction_contDiffOn
    (hflux : ContinuousOn (fun q : ℝ × ℝ => α q.1 q.2 * q.1) (Ici 0 ×ˢ Ici 0))
    (hα : ContDiffOn ℝ 1 (Function.uncurry α) (Ioi 0 ×ˢ Ioi 0))
    (hβ : ContDiffOn ℝ 1 β (Ioi 0)) (hα0 : ∀ u, 0 < u → 0 < α u 0)
    (hαu : ∀ v, 0 ≤ v → StrictMonoOn (fun u => α u v) (Ici 0))
    (hαv : ∀ u, 0 ≤ u → MonotoneOn (α u) (Ici 0))
    (hαuv : ∀ u v, 0 < u → 0 < v → deriv (α u) v ≤ deriv (fun u' => α u' v) u)
    (hβanti : AntitoneOn β (Ici 0)) (hβ0 : ∀ v, 0 < v → 0 < β v)
    (hβv : MonotoneOn (fun v => β v * v) (Ici 0)) :
    ContDiffOn ℝ 1 (aggregatedFreeFraction α β) (Ioi 0) := by
  have h : FastHyp α β := ⟨hflux, hα.differentiableOn one_ne_zero, hα0, hαu, hαv, hαuv, hβanti,
    hβ0, hβv⟩
  exact fun x hx => (freeFraction_contDiffAt h hα hβ hx).contDiffWithinAt

/-- **Density-dependent growth and removal rates.** Let
$\alpha : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$, the specific attachment rate of free
biomass, be differentiable, as a function of $(u, v)$, on $(0, \infty)^2$, with attachment flux
$(u, v) \mapsto \alpha(u, v)\,u$ continuous on $[0, \infty)^2$, let
$\beta : \mathbb{R} \to \mathbb{R}$ be the specific detachment rate of aggregated biomass, and
assume, for $u, v \ge 0$:

* $\alpha(u, 0) > 0$ when $u > 0$;
* $u \mapsto \alpha(u, v)$ is strictly increasing and $v \mapsto \alpha(u, v)$ is nondecreasing on
  $[0, \infty)$;
* $\partial\alpha/\partial v\,(u, v) \le \partial\alpha/\partial u\,(u, v)$ when $u, v > 0$;
* $\beta$ is nonincreasing on $[0, \infty)$ and $\beta(v) > 0$ when $v > 0$;
* $v \mapsto \beta(v)\,v$ is nondecreasing on $[0, \infty)$.

Let $\bar p(x)$ be a fraction $p \in (0, 1)$ with
$-\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p) = 0$, chosen by Hilbert's choice operator when
one exists and an unspecified real number otherwise. Let $\mu_u, \mu_v : \mathbb{R} \to \mathbb{R}$
be growth rates of planktonic and aggregated biomass with $\mu_v(s) < \mu_u(s)$ for $s > 0$, let
$D_u$, $D_v$ be real removal rates, and put
$\mu(s, x) = \bar p(x)\,\mu_u(s) + (1 - \bar p(x))\,\mu_v(s)$ and
$d(x) = \bar p(x)\,D_u + (1 - \bar p(x))\,D_v$. Then:

* for every $s > 0$, where the hypotheses give $\mu_v(s) < \mu_u(s)$, $x \mapsto \mu(s, x)$ is
  strictly decreasing on $(0, \infty)$;
* if $D_u = D_v$, then $d(x) = D_u$ for every real $x$;
* if $D_v < D_u$, then $d$ is strictly decreasing on $(0, \infty)$.

Source: [A. Rapaport, *Properties of the chemostat model with aggregated biomass* (Remark 1, p. 12)
(not read; unverified)][rapaport2018aggregated] for the decrease of $\mu$ in $x$, which it states
there under its Assumptions 2.1 (p. 4): $\alpha$ increasing in $u$ and $v$ with
$\partial\alpha/\partial u \ge \partial\alpha/\partial v$ at every point and $\alpha(u, 0) > 0$ for
$u > 0$, and $\beta$ decreasing with $\beta(v) > 0$ for $v > 0$ and $v \mapsto \beta(v)\,v$
increasing, without stating the regularity of $\alpha$ and $\beta$; the removal rate $d$ is defined
in its §5 (p. 14). The two statements about $d$ are from the ATLAS roadmap page *Chemostat with
planktonic and aggregated biomass and its density-dependent reduction*. The source's "increasing"
for $\alpha$ is read here as strictly increasing in $u$ and nondecreasing in $v$, the attachment
flux, through which alone $\alpha$ enters the equation defining $\bar p(x)$ for $x > 0$, is taken
continuous on $[0, \infty)^2$ so that the left-hand side of that equation is continuous in $p$ on
$[0, 1]$ for $x > 0$, and $\alpha$ is taken differentiable on $(0, \infty)^2$, where its partial
derivatives appear in the hypotheses. -/
theorem aggregatedGrowth_aggregatedRemoval {μu μv : ℝ → ℝ} {Du Dv : ℝ}
    (hflux : ContinuousOn (fun q : ℝ × ℝ => α q.1 q.2 * q.1) (Ici 0 ×ˢ Ici 0))
    (hαd : DifferentiableOn ℝ (Function.uncurry α) (Ioi 0 ×ˢ Ioi 0))
    (hα0 : ∀ u, 0 < u → 0 < α u 0)
    (hαu : ∀ v, 0 ≤ v → StrictMonoOn (fun u => α u v) (Ici 0))
    (hαv : ∀ u, 0 ≤ u → MonotoneOn (α u) (Ici 0))
    (hαuv : ∀ u v, 0 < u → 0 < v → deriv (α u) v ≤ deriv (fun u' => α u' v) u)
    (hβanti : AntitoneOn β (Ici 0)) (hβ0 : ∀ v, 0 < v → 0 < β v)
    (hβv : MonotoneOn (fun v => β v * v) (Ici 0)) (hμuv : ∀ s, 0 < s → μv s < μu s) :
    (∀ s, 0 < s → StrictAntiOn (aggregatedGrowth μu μv α β s) (Ioi 0)) ∧
    (Du = Dv → ∀ x, aggregatedRemoval α β Du Dv x = Du) ∧
    (Dv < Du → StrictAntiOn (aggregatedRemoval α β Du Dv) (Ioi 0)) := by
  have hanti := freeFraction_strictAntiOn
    (⟨hflux, hαd, hα0, hαu, hαv, hαuv, hβanti, hβ0, hβv⟩ : FastHyp α β)
  refine ⟨fun s hs x₁ hx₁ x₂ hx₂ hlt => ?_, fun hD x => ?_, fun hD x₁ hx₁ x₂ hx₂ hlt => ?_⟩
  · have h1 := hanti hx₁ hx₂ hlt
    have h2 := hμuv s hs
    simp only [aggregatedGrowth]
    nlinarith
  · simp only [aggregatedRemoval, hD]
    ring
  · have h1 := hanti hx₁ hx₂ hlt
    simp only [aggregatedRemoval]
    nlinarith

/-- **Free fraction for linear attachment and constant detachment.** Let $a, b > 0$, let the
specific attachment rate of free biomass be $\alpha(u, v) = a(u + v)$ and the specific detachment
rate of aggregated biomass be $\beta(v) = b$, and let $\bar p(x)$ be a fraction $p \in (0, 1)$ with
$-\alpha(px, (1 - p)x)\,p + \beta((1 - p)x)\,(1 - p) = 0$, chosen by Hilbert's choice operator when
one exists and an unspecified real number otherwise. Then for every $x > 0$,
$\bar p(x) = 1/(1 + ax/b)$.

Source: [A. Rapaport, *Properties of the chemostat model with aggregated biomass* ((4.5), p. 12)
(not read; unverified)][rapaport2018aggregated], for the attachment and detachment rates (3.7) of
p. 6, with positive constants $a$ and $b$. -/
theorem aggregatedFreeFraction_linear {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    aggregatedFreeFraction (fun u v => a * (u + v)) (fun _ => b) x = 1 / (1 + a * x / b) := by
  have hden : 0 < 1 + a * x / b := by positivity
  have hroot : ∀ q, aggregatedFractionRate (fun u v => a * (u + v)) (fun _ => b) x q = 0 ↔
      q = 1 / (1 + a * x / b) := by
    intro q
    simp only [aggregatedFractionRate]
    rw [eq_div_iff hden.ne']
    constructor
    · intro hq
      field_simp
      linear_combination -hq
    · intro hq
      field_simp at hq
      linear_combination -hq
  have hex : ∃ q, q ∈ Ioo (0 : ℝ) 1 ∧
      aggregatedFractionRate (fun u v => a * (u + v)) (fun _ => b) x q = 0 := by
    refine ⟨1 / (1 + a * x / b), ⟨by positivity, ?_⟩, (hroot _).2 rfl⟩
    rw [div_lt_one hden]
    have : 0 < a * x / b := by positivity
    linarith
  exact (hroot _).1 (Classical.epsilon_spec hex).2

end FastAttachment

end Domains.Biology.Dynamics.AggregatedBiomassChemostat
