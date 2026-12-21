/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.ScalarStability

/-!
# Positive equilibria and the resection map for Gompertz growth with surface loss

The continuous model has vector field `r V log (K/V) - loss V^(2/3)`, with positive rate,
capacity and loss coefficient. An equilibrium of this field and a fixed point of the
instantaneous affine jump `V ↦ (1 - η) V + ε` solve different equations. Postoperative
parameters may differ from those before the jump; the equilibrium calculation applies to either.

Volume is nonnegative. We use real functions for differentiation; the zero value of the field
is the extension at the boundary, not an input to its positive-volume balance equation.

## Reference

* Sumit Roy, “A Mathematical Model to Predict Growth and Treatment for UPS Cancer”,
  Bulletin of Mathematical Biology 88, 122 (2026), <https://doi.org/10.1007/s11538-026-01694-4>.
  Equations (2.1)–(2.5), Theorems 2.2, 3.1, 3.2 and Proposition 1 in the author's version
  <https://arxiv.org/html/2512.21620v3>.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.GompertzSurfaceLoss

/-- The Gompertz field with surface loss is `f(V) = r V log(K/V) − loss V^(2/3)` for
positive volume `V`; its extension to the boundary is `f(0) = 0`. -/
noncomputable def growth (r K loss V : ℝ) : ℝ :=
  r * V * Real.log (K / V) - loss * V ^ (2 / 3 : ℝ)

/-- The affine resection map is `R(V) = (1 − η)V + ε`, with efficiency `η` and residual term
`ε`. In particular `R(0) = ε`. -/
def resection (η ε V : ℝ) : ℝ := (1 - η) * V + ε

/-- For `V > 0`, the field vanishes at `V` if and only if
`r log(K/V) = loss V^(−1/3)`. Dividing the field by the volume is valid only away from zero. -/
theorem growth_eq_zero_iff {r K loss V : ℝ} (hV : 0 < V) :
    growth r K loss V = 0 ↔ r * Real.log (K / V) = loss * V ^ (-1 / 3 : ℝ) := by
  have hp : V ^ (2 / 3 : ℝ) = V ^ (-1 / 3 : ℝ) * V := by
    rw [← Real.rpow_add_one hV.ne']; norm_num
  rw [growth, hp, sub_eq_zero, mul_right_comm r V, ← mul_assoc, mul_left_inj' hV.ne']

/-- Every positive equilibrium lies strictly below capacity when the model coefficients are
positive. This bounds a given equilibrium; it does not assert that one exists. -/
theorem equilibrium_lt_capacity {r K loss V : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hloss : 0 < loss) (hV : 0 < V) (heq : growth r K loss V = 0) : V < K := by
  have hbal := (growth_eq_zero_iff hV).mp heq
  have hlog : 0 < Real.log (K / V) := by
    apply pos_of_mul_pos_right _ hr.le
    rw [hbal]
    exact mul_pos hloss (Real.rpow_pos_of_pos hV _)
  exact (one_lt_div hV).mp ((Real.log_pos_iff (div_pos hK hV).le).mp hlog)

private theorem growth_hasDerivAt {r K loss V : ℝ} (hK : 0 < K) (hV : 0 < V) :
    HasDerivAt (growth r K loss)
      (r * Real.log (K / V) - r - (2 / 3) * loss * V ^ (-1 / 3 : ℝ)) V := by
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (K / x)) (-1 / V) V := by
    convert (((hasDerivAt_const V K).fun_div (hasDerivAt_id' V) hV.ne').log
      (div_pos hK hV).ne') using 1
    field_simp
    ring
  have hpow := Real.hasDerivAt_rpow_const (p := (2 / 3 : ℝ)) (Or.inl hV.ne')
  have h := (((hasDerivAt_id' V).const_mul r).fun_mul hlog).sub (hpow.const_mul loss)
  convert h using 1
  · rfl
  · rw [show (2 / 3 - 1 : ℝ) = -1 / 3 by norm_num]
    field_simp
    ring

/-- Let `f` be the Gompertz growth field. If `K > 0`, `V > 0` and `f(V) = 0`, then `f`
has derivative `−α` at `V`, where `α = r − loss V^(−1/3)/3 = r (1 − log(K/V)/3)`.
This is a decay rate for the linearized equation when `α > 0`. -/
theorem equilibrium_linearization {r K loss V : ℝ} (hK : 0 < K) (hV : 0 < V)
    (heq : growth r K loss V = 0) :
    HasDerivAt (growth r K loss) (-(r - loss * V ^ (-1 / 3 : ℝ) / 3)) V ∧
      r - loss * V ^ (-1 / 3 : ℝ) / 3 = r * (1 - Real.log (K / V) / 3) := by
  have hbal := (growth_eq_zero_iff hV).mp heq
  constructor
  · convert growth_hasDerivAt (r := r) (loss := loss) hK hV using 1
    rw [hbal]
    ring
  · linear_combination hbal / 3

/-- Let `r,K,V > 0` and let `V` be an equilibrium of the growth field `f`.
Then `−f′(V) > 0` if and only if `K exp(−3) < V`. Equality at the cutoff is not decay. -/
theorem equilibrium_decay_iff {r K loss V : ℝ} (hr : 0 < r) (hK : 0 < K) (hV : 0 < V)
    (heq : growth r K loss V = 0) :
    0 < -deriv (growth r K loss) V ↔ K * Real.exp (-3) < V := by
  obtain ⟨hd, hrate⟩ := equilibrium_linearization hK hV heq
  rw [hd.deriv, neg_neg, hrate, mul_pos_iff_of_pos_left hr]
  calc
    0 < 1 - Real.log (K / V) / 3 ↔ Real.log (K / V) < 3 := by constructor <;> intro h <;> linarith
    _ ↔ K / V < Real.exp 3 := Real.log_lt_iff_lt_exp (div_pos hK hV)
    _ ↔ K * Real.exp (-3) < V := by
      rw [div_lt_iff₀ hV, Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_comm]

/-- Suppose `K,V > 0`, `f(V) = 0` and `a ≤ b`. If `x` is continuous on `[a,b]` and solves
`x′(t) = f′(V)x(t)` from the right for `a ≤ t < b`, then `x(b) = x(a) exp(−α(b−a))`,
where `α = r(1 − log(K/V)/3)`. This equality is for the linearized equation. -/
theorem linearized_perturbation {r K loss V a b : ℝ} (hK : 0 < K) (hV : 0 < V)
    (heq : growth r K loss V = 0) (hab : a ≤ b) {x : ℝ → ℝ}
    (hc : ContinuousOn x (Set.Icc a b))
    (hx : ∀ t ∈ Set.Ico a b,
      HasDerivWithinAt x (deriv (growth r K loss) V * x t) (Set.Ici t) t) :
    x b = x a * Real.exp (-(r * (1 - Real.log (K / V) / 3)) * (b - a)) := by
  let d := deriv (growth r K loss) V
  let y := fun t : ℝ ↦ x a * Real.exp (d * (t - a))
  have hy (t : ℝ) : HasDerivAt y (d * y t) t := by
    have h := (((hasDerivAt_id' t).sub_const a).const_mul d).exp.const_mul (x a)
    convert h using 1
    dsimp [y]
    ring
  have hxy := ODE_solution_unique (v := fun _ u ↦ d * u) (g := y)
    (fun _ ↦ lipschitzWith_smul d) hc hx (fun t _ ↦ (hy t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hy t).hasDerivWithinAt) (by simp [y])
  obtain ⟨hd, hrate⟩ := equilibrium_linearization hK hV heq
  simpa only [y, d, hd.deriv, hrate] using hxy (Set.right_mem_Icc.mpr hab)

/-- Let `r,K,V > 0`, `f(V) = 0` and `V > K exp(−3)`. There exist `δ,C,c > 0` such that
any forward solution `x′ = f(x)` with `|x(0)−V| < δ` satisfies
`|x(t)−V| ≤ C exp(−ct) |x(0)−V|` for all `t ≥ 0`. Only the right derivative is needed at
zero. The nonlinear decay constant `c` is not asserted to be the exact linearized rate. -/
theorem equilibrium_local_decay {r K loss V : ℝ} (hr : 0 < r) (hK : 0 < K) (hV : 0 < V)
    (heq : growth r K loss V = 0) (hupper : K * Real.exp (-3) < V) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧ ∀ x : ℝ → ℝ,
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt x (growth r K loss (x t)) (Set.Ici 0) t) →
      |x 0 - V| < δ → ∀ t, 0 ≤ t → |x t - V| ≤ C * Real.exp (-(c * t)) * |x 0 - V| := by
  have hd := (equilibrium_linearization hK hV heq).1
  have hneg := (equilibrium_decay_iff hr hK hV heq).2 hupper
  rw [hd.deriv] at hneg
  obtain ⟨δ, C, c, hδ, hC, hc, hdec⟩ :=
    MathlibExt.Analysis.ODE.ScalarStability.scalar_sign_decay_of_hasDerivAt heq hd (neg_pos.mp hneg)
  refine ⟨δ, C, c, hδ, hC, hc, fun x hx hinit t ht ↦ ?_⟩
  -- Extend to negative times by the tangent line. This leaves the forward path unchanged
  -- and supplies the two-sided derivative at zero required by the scalar decay lemma.
  let s := growth r K loss (x 0)
  let y := fun u : ℝ ↦ if 0 ≤ u then x u else x 0 + s * u
  have hpos (u : ℝ) (hu : 0 ≤ u) : y u = x u := by simp [y, hu]
  have hy (u : ℝ) (hu : 0 ≤ u) : HasDerivAt y (growth r K loss (y u)) u := by
    rw [hpos _ hu]
    have hR := (hx u hu).congr_of_mem (fun z hz ↦ hpos z hz) hu
    rcases hu.eq_or_lt with rfl | hu'
    · have hL : HasDerivWithinAt y s (Set.Iic 0) 0 := by
        have h := ((hasDerivAt_const_mul (x := 0) s).const_add (x 0)).hasDerivWithinAt
          (s := Set.Iic 0)
        apply h.congr_of_mem _ le_rfl
        intro z hz
        rcases lt_or_eq_of_le hz with hz | rfl
        · simp [y, not_le.mpr hz]
        · simp [y]
      simpa only [Set.Iic_union_Ici, hasDerivWithinAt_univ] using hL.union hR
    · exact hR.hasDerivAt (Ici_mem_nhds hu')
  simpa only [hpos _ ht, hpos _ le_rfl] using
    hdec y hy (by simpa only [hpos _ le_rfl] using hinit) t ht

/-- For `η ≤ 1` and arbitrary real inputs `v,w`, the affine jump `R` satisfies
`dist(R(v), R(w)) = (1 − η) dist(v,w)`. At `η = 1` both images equal `ε`. -/
theorem resection_dist {η : ℝ} (hη : η ≤ 1) (ε v w : ℝ) :
    dist (resection η ε v) (resection η ε w) = (1 - η) * dist v w := by
  rw [Real.dist_eq, Real.dist_eq, resection, resection,
    show (1 - η) * v + ε - ((1 - η) * w + ε) = (1 - η) * (v - w) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hη)]

/-- For `0 < η < 1` and any real `ε`, the affine jump `R(V) = (1 − η)V + ε` is a contraction
of `ℝ` with Lipschitz constant `1 − η`. -/
theorem resection_contracting {η : ℝ} (hη : 0 < η) (hη₁ : η < 1) (ε : ℝ) :
    ContractingWith ⟨1 - η, sub_nonneg.mpr hη₁.le⟩ (resection η ε) := by
  refine ⟨?_, lipschitzWith_iff_dist_le_mul.mpr fun v w ↦ (resection_dist hη₁.le ε v w).le⟩
  change 1 - η < 1
  linarith

/-- If `η ≤ 1` and `V ≥ 0`, then `ε ≤ R(V) = (1 − η)V + ε`, with no sign restriction
on `ε`. The bound is attained at `V = 0` and, if `η = 1`, at every input. -/
theorem residual_le_resection {η ε V : ℝ} (hη : η ≤ 1) (hV : 0 ≤ V) :
    ε ≤ resection η ε V :=
  le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hη) hV)

/-- With positive retained fraction, only the zero-volume endpoint attains the residual term;
positive volumes map strictly above it. -/
theorem residual_lt_resection_iff {η ε V : ℝ} (hη : η < 1) :
    ε < resection η ε V ↔ 0 < V := by
  change ε < (1 - η) * V + ε ↔ 0 < V
  simpa only [lt_add_iff_pos_left] using (mul_pos_iff_of_pos_left (sub_pos.mpr hη) :
    0 < (1 - η) * V ↔ 0 < V)

/-- For nonzero efficiency there is exactly one fixed point of the affine map, `ε / η`.
For the model's positive `ε` and `η`, this point belongs to the positive volume domain. -/
theorem resection_fixed_iff {η ε V : ℝ} (hη : η ≠ 0) :
    resection η ε V = V ↔ V = ε / η := by
  rw [eq_div_iff hη, resection]
  constructor <;> intro h <;> linarith only [h]

/-- For `η > 0` and `ε > 0`, `R(V) < V` if and only if `ε/η < V`, equivalently
`η V/ε > 1`. The strict inequalities exclude the fixed point. -/
theorem resection_reduces_iff {η ε V : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    (resection η ε V < V ↔ ε / η < V) ∧ (ε / η < V ↔ 1 < η * V / ε) := by
  rw [resection, div_lt_iff₀ hη, one_lt_div hε, mul_comm η V]
  exact ⟨by constructor <;> intro h <;> linarith only [h], Iff.rfl⟩

/-- For `0 < η < 1` and `ε > 0`, let `R(V) = (1 − η)V + ε`, `V* = ε/η` and `ζ = ηV/ε`.
If `ζ > 1`, then `V* < R(V) < V`. If `ζ = 1`, then `V = V*` and `R(V) = V`.
If `ζ < 1`, then `V < R(V) < V*`. -/
theorem resection_regimes {η ε : ℝ} (hη : 0 < η) (hη₁ : η < 1) (hε : 0 < ε) (V : ℝ) :
    let R := resection η ε
    let fixed := ε / η
    let ratio := η * V / ε
    (1 < ratio → fixed < R V ∧ R V < V) ∧
    (ratio = 1 → V = fixed ∧ R V = V) ∧
    (ratio < 1 → V < R V ∧ R V < fixed) := by
  dsimp only
  have mono : StrictMono (resection η ε) := fun _ _ h ↦
    add_lt_add_left (mul_lt_mul_of_pos_left h (sub_pos.mpr hη₁)) ε
  have hfix : resection η ε (ε / η) = ε / η := (resection_fixed_iff hη.ne').2 rfl
  obtain ⟨hred, hratio⟩ := resection_reduces_iff (V := V) hη hε
  refine ⟨fun h ↦ ⟨hfix ▸ mono (hratio.mpr h), hred.mpr (hratio.mpr h)⟩, ?_, ?_⟩
  · intro h
    have he : V = ε / η := (eq_div_iff hη.ne').2 (by
      rw [div_eq_iff hε.ne', one_mul] at h
      simpa only [mul_comm] using h)
    exact ⟨he, (resection_fixed_iff hη.ne').2 he⟩
  · intro h
    have hlt := (div_lt_one hε).1 h
    have hV : V < ε / η := (lt_div_iff₀ hη).2 (by simpa only [mul_comm] using hlt)
    exact ⟨by unfold resection; linarith only [hlt], hfix ▸ mono hV⟩

end Domains.Biology.CancerGenomics.GompertzSurfaceLoss
