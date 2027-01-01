/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.FiniteClock
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.Analysis.ODE.RectangularInvariant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boundary dynamics of the variable-dilution chemostat

Coordinates `0, 1, 2` denote nutrient, suspended biomass and wall biomass respectively.
The physical field is used strictly below capacity; the rescaled field extends to capacity.
At the critical sloughing rate, `critical_orbit_infinite_clock` gives a trajectory that
approaches the clogged state only at infinite physical time.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace BiofilmChemostat

/-- For capacity `c`, attachment and detachment rates `α, β`, and growth functions `f, g`,
the dimensionless physical-time field at `(S,u,w)` has components
`D(1-S)-f(S)u-g(S)w`, `(f(S)-D)u-αu+βw`, and `(g(S)-β)w+αu`, where `D=c/(c-w)`.
All parameters and coordinates are real. Division is totalized; only `w < c`, `0 < c`
represents the original reactor.

Sources: X. Duan and S. S. Pilyugin, *A Chemostat Model with Variable Dilution Rate Due to
Biofilm Growth*, arXiv:2411.05213v1, Eqs. (3) and (5). -/
noncomputable def physicalField (c α β : ℝ) (f g : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let D := c / (c - x 2)
  ![D * (1 - x 0) - f (x 0) * x 1 - g (x 0) * x 2,
    (f (x 0) - D) * x 1 - α * x 1 + β * x 2, (g (x 0) - β) * x 2 + α * x 1]

/-- For real `c, α, β`, real functions `f, g`, and state `(S,u,w)`, put `q=1-w/c`.
The rescaled field is `(1-S-q(uf(S)+wg(S)), -u+q((f(S)-α)u+βw), q(αu+(g(S)-β)w))`.
Real division is totalized; in the model `c > 0`, and `w=c` is included.

Sources: X. Duan and S. S. Pilyugin, *A Chemostat Model with Variable Dilution Rate Due to
Biofilm Growth*, arXiv:2411.05213v1, Eq. (7). -/
noncomputable def rescaledField (c α β : ℝ) (f g : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let q := 1 - x 2 / c
  ![1 - x 0 - q * (x 1 * f (x 0) + x 2 * g (x 0)),
    -x 1 + q * ((f (x 0) - α) * x 1 + β * x 2), q * (α * x 1 + (g (x 0) - β) * x 2)]

/-- For real capacity `c`, the closed state space consists of triples `(S,u,w)` with
`0 ≤ S ≤ 1`, `0 ≤ u` and `0 ≤ w ≤ c`.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, §2 immediately before Theorem 2.1. -/
def stateSpace (c : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ c}

/-- At any triple with wall biomass `w < c` and capacity `c > 0`, for arbitrary real rates
`α, β` and growth functions `f, g`, the rescaled field is `1-w/c` times the physical field.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, Eq. (6) and Remark 3.3. -/
theorem rescaledField_eq_smul {c : ℝ} (hc : 0 < c) (α β : ℝ) (f g : ℝ → ℝ)
    {x : Fin 3 → ℝ} (hw : x 2 < c) :
    rescaledField c α β f g x = (1 - x 2 / c) • physicalField c α β f g x := by
  funext i
  fin_cases i
  · simp [rescaledField, physicalField, Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne', (sub_pos.mpr hw).ne']; ring
  · simp [rescaledField, physicalField, Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne', (sub_pos.mpr hw).ne']; ring
  · change (1 - x 2 / c) * (α * x 1 + (g (x 0) - β) * x 2) =
      (1 - x 2 / c) * ((g (x 0) - β) * x 2 + α * x 1)
    rw [add_comm (α * x 1)]

private theorem sum_field (c α β : ℝ) (f g : ℝ → ℝ) (x : Fin 3 → ℝ) :
    rescaledField c α β f g x 0 + rescaledField c α β f g x 1 + rescaledField c α β f g x 2 =
      1 - x 0 - x 1 := by
  simp [rescaledField]
  ring

/-- If `c, α, β > 0`, `f(0)=g(0)=0`, and `(S,u,w)` is in the closed state space on at least
one face (`S=0`, `S=1`, `u=0`, `w=0` or `w=c`), its rescaled field vanishes exactly when it
is washout `(1,0,0)` or the clogged state `(1,0,c)`. No monotonicity of `f, g` is needed.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, §3, Eq. (8) and the paragraph following it. -/
theorem boundary_equilibria {c α β : ℝ} (hc : 0 < c) (hα : 0 < α) (hβ : 0 < β)
    {f g : ℝ → ℝ} (hf : f 0 = 0) (hg : g 0 = 0) {x : Fin 3 → ℝ} (hx : x ∈ stateSpace c)
    (hb : x 0 = 0 ∨ x 0 = 1 ∨ x 1 = 0 ∨ x 2 = 0 ∨ x 2 = c) :
    rescaledField c α β f g x = 0 ↔ x = ![1, 0, 0] ∨ x = ![1, 0, c] := by
  constructor
  · intro he
    have hbalance := sum_field c α β f g x
    rw [he] at hbalance
    have hsu : x 0 + x 1 = 1 := by simpa using (show x 0 + x 1 = 1 by
      change 0 + 0 + 0 = 1 - x 0 - x 1 at hbalance
      linarith)
    have e0 := congrFun he 0
    have e1 := congrFun he 1
    have e2 := congrFun he 2
    have hu : x 1 = 0 := by
      rcases hb with h | h | h | h | h
      · simp [rescaledField, h, hf, hg] at e0
      · linarith
      · exact h
      · simpa [rescaledField, h, hα.ne'] using e2
      · simpa [rescaledField, h, hc.ne'] using e1
    have hs : x 0 = 1 := by linarith
    have hw : x 2 = 0 ∨ x 2 = c := by
      by_contra! h
      have hp : 0 < 1 - x 2 / c := sub_pos.mpr ((div_lt_one hc).2 (lt_of_le_of_ne hx.2.2.2.2 h.2))
      have hz : 0 < (1 - x 2 / c) * (β * x 2) :=
        mul_pos hp (mul_pos hβ (lt_of_le_of_ne hx.2.2.2.1 h.1.symm))
      simp [rescaledField, hu, hz.ne'] at e1
    rcases hw with h | h
    · left; funext i; fin_cases i <;> simp [hs, hu, h]
    · right; funext i; fin_cases i <;> simp [hs, hu, h]
  · rintro (rfl | rfl) <;> funext i <;> fin_cases i <;> simp [rescaledField, hc.ne']

private noncomputable def faces : Fin 6 → (Fin 3 → ℝ) →L[ℝ] ℝ :=
  let π (i : Fin 3) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i
  ![-π 0, π 0, -π 1, -π 2, π 2, π 0 + π 1 + π 2]

private noncomputable def bounds (c M : ℝ) : Fin 6 → ℝ := ![0, 1, 0, 0, c, M]

open MathlibExt.Analysis.ODE

private lemma mem_cut {c M : ℝ} {x : Fin 3 → ℝ} :
    x ∈ polyhedron faces (bounds c M) ↔ x ∈ stateSpace c ∧ x 0 + x 1 + x 2 ≤ M := by
  constructor
  · intro h
    exact ⟨⟨by simpa [faces, bounds] using h 0, h 1, by simpa [faces, bounds] using h 2,
      by simpa [faces, bounds] using h 3, h 4⟩, h 5⟩
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, h5⟩ i
    fin_cases i <;> simp_all [faces, bounds]

private lemma inward {c α β M : ℝ} (hc : 0 < c) (ha : 0 ≤ α) (hb : 0 ≤ β) (hM : 1 + c ≤ M)
    {f g : ℝ → ℝ} (hf : f 0 = 0) (hg : g 0 = 0) (hf1 : 0 ≤ f 1) (hg1 : 0 ≤ g 1)
    (x : Fin 3 → ℝ) (hx : x ∈ polyhedron faces (bounds c M)) (i : Fin 6)
    (he : faces i x = bounds c M i) : faces i (rescaledField c α β f g x) ≤ 0 := by
  obtain ⟨⟨hs, hs', hu, hw, hw'⟩, _⟩ := mem_cut.mp hx
  have hq : 0 ≤ 1 - x 2 / c := sub_nonneg.mpr ((div_le_one hc).2 hw')
  fin_cases i
  · have hz : x 0 = 0 := by simpa [faces, bounds] using he
    simp [faces, rescaledField, hz, hf, hg]
  · have hz : x 0 = 1 := he
    simpa [faces, rescaledField, hz] using
      mul_nonneg hq (add_nonneg (mul_nonneg hu hf1) (mul_nonneg hw hg1))
  · have hz : x 1 = 0 := by simpa [faces, bounds] using he
    simpa [faces, rescaledField, hz] using mul_nonneg hq (mul_nonneg hb hw)
  · have hz : x 2 = 0 := by simpa [faces, bounds] using he
    simpa [faces, rescaledField, hz] using mul_nonneg ha hu
  · have hz : x 2 = c := he
    simp [faces, rescaledField, hz, hc.ne']
  · change x 0 + x 1 + x 2 = M at he
    change rescaledField c α β f g x 0 + rescaledField c α β f g x 1 +
      rescaledField c α β f g x 2 ≤ 0
    rw [sum_field]; linarith

private lemma field_lipschitz {c α β : ℝ} {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) : LocallyLipschitz (rescaledField c α β f g) := by
  apply ContDiff.locallyLipschitz (𝕂 := ℝ)
  apply contDiff_pi.2
  intro i
  fin_cases i <;> dsimp [rescaledField] <;> fun_prop

/-- Suppose `c > 0`, `α,β ≥ 0` and `f,g : ℝ → ℝ` are continuously differentiable, zero at
zero and nonnegative at one. Every initial triple in `0 ≤ S ≤ 1`, `u ≥ 0`, `0 ≤ w ≤ c`
has a global forward solution of the rescaled field staying in this region; any other forward
solution with the same initial state agrees with it on `[0,∞)`. Here both solutions are
curves on `ℝ` satisfying the equation with a two-sided derivative (`HasDerivAt`) at every
`t ≥ 0`, including `t = 0`. The auxiliary bound is
`S+u+w ≤ max(1+c,S(0)+u(0)+w(0))` throughout. These hypotheses do not require monotonicity.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, Theorem 2.1. The bound from the total
balance and the weaker growth-function assumptions are derived here. -/
theorem exists_unique_forward {c α β : ℝ} (hc : 0 < c) (ha : 0 ≤ α) (hb : 0 ≤ β)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf1 : 0 ≤ f 1) (hg1 : 0 ≤ g 1) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ stateSpace c) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = x₀ ∧ (∀ t ≥ 0, x t ∈ stateSpace c ∧
      x t 0 + x t 1 + x t 2 ≤ max (1 + c) (x₀ 0 + x₀ 1 + x₀ 2) ∧
      HasDerivAt x (rescaledField c α β f g (x t)) t) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = x₀ → (∀ t ≥ 0, HasDerivAt y (rescaledField c α β f g (y t)) t) →
        EqOn y x (Ici 0) := by
  let M := max (1 + c) (x₀ 0 + x₀ 1 + x₀ 2)
  have hinit : x₀ ∈ polyhedron faces (bounds c M) := mem_cut.mpr ⟨hx₀, le_max_right ..⟩
  have hbd := inward hc ha hb (le_max_left (1 + c) (x₀ 0 + x₀ 1 + x₀ 2)) hf0 hg0 hf1 hg1
  have hL := field_lipschitz (c := c) (α := α) (β := β) hf hg
  have hB : Bornology.IsBounded (polyhedron faces (bounds c M)) := by
    apply (isCompact_Icc : IsCompact (Icc (0 : Fin 3 → ℝ) (fun _ ↦ M))).isBounded.subset
    intro z hz
    obtain ⟨⟨h0, _, h1, h2, _⟩, hsum⟩ := mem_cut.mp hz
    constructor <;> intro i <;> fin_cases i <;> simp <;> linarith
  obtain ⟨x, h0, h⟩ := exists_forward_solution_polyhedron hL hB hbd 0 hinit
  refine ⟨x, h0, fun t ht ↦ ⟨(mem_cut.mp (h t ht).1).1, (mem_cut.mp (h t ht).1).2,
    (h t ht).2⟩, fun y hy hyd ↦ ?_⟩
  exact eqOn_Ici_of_polyhedron hL hB hbd hyd (fun t ht ↦ (h t ht).2) (hy ▸ hinit) (hy.trans h0.symm)

/-- Let `c > 0`, `α, β` be real and `g` continuous at one with `β < g(1)`. Suppose a rescaled
forward trajectory in the state space converges to `(1,0,c)` and the physical clock has
speed `1-w/c` for nonnegative rescaled time. Then the clock has a finite real limit. No
exponential rate of convergence of the trajectory is assumed. The function `f` is arbitrary.

Sources: Duan and Pilyugin, arXiv:2411.05213v1, Eq. (6) and Lemma 4.2, in the regime
`ν = g(1)-β > 0` used in its proof. -/
theorem finite_clock_of_clogging {c α β : ℝ} (hc : 0 < c) {f g : ℝ → ℝ}
    (hg : ContinuousAt g 1) (hβ : β < g 1) {x : ℝ → Fin 3 → ℝ} {t : ℝ → ℝ}
    (hx : ∀ s ≥ 0, HasDerivAt x (rescaledField c α β f g (x s)) s)
    (hΩ : ∀ s ≥ 0, x s ∈ stateSpace c) (hlim : Tendsto x atTop (𝓝 ![1, 0, c]))
    (hclock : ∀ s ≥ 0, HasDerivAt t (1 - x s 2 / c) s) : ∃ L : ℝ, Tendsto t atTop (𝓝 L) := by
  let q (s : ℝ) := 1 - x s 2 / c
  let a (s : ℝ) := (α * x s 1 + (g (x s 0) - β) * x s 2) / c
  have hS : Tendsto (fun s ↦ x s 0) atTop (𝓝 1) := tendsto_pi_nhds.mp hlim 0
  have hu : Tendsto (fun s ↦ x s 1) atTop (𝓝 0) := tendsto_pi_nhds.mp hlim 1
  have hw : Tendsto (fun s ↦ x s 2) atTop (𝓝 c) := tendsto_pi_nhds.mp hlim 2
  have hlimA : Tendsto a atTop (𝓝 (g 1 - β)) := by
    simpa [a, hc.ne'] using
      ((hu.const_mul α).add (((hg.tendsto.comp hS).sub_const β).mul hw)).div_const c
  let k := (g 1 - β) / 2
  have hk : 0 < k := by dsimp [k]; linarith
  have hevent : ∀ᶠ s in atTop, k < a s :=
    hlimA (Ioi_mem_nhds (show k < g 1 - β by dsimp [k]; linarith))
  apply exists_clock_limit_of_speed_decay (q := q) (v := fun s ↦ -a s * q s) hk
  filter_upwards [hevent, eventually_ge_atTop (0 : ℝ)] with s hs hs0
  have hq : 0 ≤ q s := sub_nonneg.mpr ((div_le_one hc).2 (hΩ s hs0).2.2.2.2)
  refine ⟨hclock s hs0, ?_, hq, mul_le_mul_of_nonneg_right (neg_le_neg hs.le) hq⟩
  convert (((hasDerivAt_pi.mp (hx s hs0) 2).div_const c).const_sub 1) using 1
  dsimp [q, a, rescaledField]
  ring

private noncomputable def low : Fin 3 → ℝ := ![0, 1/2, 1/2]
private noncomputable def high : Fin 3 → ℝ := ![1/100, 2, 2]

-- Coordinates: r = 1-w, U = u/r, H = (1-S)/r. These formulas also extend to r=0.
private noncomputable def coeff (z : Fin 3 → ℝ) : ℝ := 6 * z 1 - z 2 * (1 - z 0)

private noncomputable def lifted (z : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r := z 0
  let U := z 1
  let H := z 2
  let S := 1 - r * H
  let k := coeff z
  ![-k * r ^ 2, 1 - r - U + (r * U) * (S - 6 + k),
    -H + S * (1 - r + r * U) + (r * H) * k]

private theorem kbounds {z : Fin 3 → ℝ} (hz : z ∈ Icc low high) :
    1 ≤ coeff z ∧ coeff z ≤ 12 := by
  have hr : 0 ≤ z 0 := hz.1 0
  have hr' : z 0 ≤ 1/100 := hz.2 0
  have hu : 1/2 ≤ z 1 := hz.1 1
  have hu' : z 1 ≤ 2 := hz.2 1
  have hh : 1/2 ≤ z 2 := hz.1 2
  have hh' : z 2 ≤ 2 := hz.2 2
  dsimp [coeff]
  constructor <;> nlinarith [mul_nonneg hr (show 0 ≤ z 2 by linarith),
    mul_nonneg (show 0 ≤ z 2 by linarith) (show 0 ≤ 1 - z 0 by linarith)]

private theorem lift_inward (z : Fin 3 → ℝ) (hz : z ∈ Icc low high) (i : Fin 3) :
    (z i = low i → 0 ≤ lifted z i) ∧ (z i = high i → lifted z i ≤ 0) := by
  have hr : 0 ≤ z 0 := hz.1 0
  have hr' : z 0 ≤ 1/100 := hz.2 0
  have hu : 1/2 ≤ z 1 := hz.1 1
  have hu' : z 1 ≤ 2 := hz.2 1
  have hh : 1/2 ≤ z 2 := hz.1 2
  have hh' : z 2 ≤ 2 := hz.2 2
  obtain ⟨hk, hk'⟩ := kbounds hz
  have hprod (v : ℝ) (h : 1/2 ≤ v) (h' : v ≤ 2) : 0 ≤ z 0 * v ∧ z 0 * v ≤ 1/50 := by
    refine ⟨mul_nonneg hr (by linarith), ?_⟩
    nlinarith [mul_nonneg hr (sub_nonneg.mpr h')]
  obtain ⟨hp, hp'⟩ := hprod _ hu hu'
  obtain ⟨hj, hj'⟩ := hprod _ hh hh'
  let S := 1 - z 0 * z 2
  let b := 1 - z 0 + z 0 * z 1
  have hs : 49/50 ≤ S := by dsimp [S]; linarith
  have hs' : S ≤ 1 := by dsimp [S]; linarith
  have hb : 99/100 ≤ b := by dsimp [b]; linarith
  have hb' : b ≤ 51/50 := by dsimp [b]; linarith
  have hsb : 9/10 ≤ S * b := by
    nlinarith only [mul_le_mul hs hb (by norm_num) (show 0 ≤ S by linarith)]
  have hsb' : S * b ≤ 51/50 := by
    nlinarith only [mul_le_mul hs' hb' (show 0 ≤ b by linarith) zero_le_one]
  have hterm : -(6/50) ≤ (z 0 * z 1) * (S - 6 + coeff z) := by
    nlinarith only [mul_nonneg hp (show 0 ≤ S + coeff z by linarith), hp']
  have hterm' : (z 0 * z 1) * (S - 6 + coeff z) ≤ 12/50 := by
    nlinarith only [mul_nonneg hp (show 0 ≤ 12 - (S - 6 + coeff z) by linarith), hp']
  have hwk := mul_le_mul hj' hk' (show 0 ≤ coeff z by linarith) (by norm_num : (0:ℝ) ≤ 1/50)
  fin_cases i
  · constructor
    · intro h; change z 0 = 0 at h; simp [lifted, h]
    · intro _; change -coeff z * z 0 ^ 2 ≤ 0
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  · change (z 1 = 1/2 → 0 ≤ 1 - z 0 - z 1 + (z 0 * z 1) * (S - 6 + coeff z)) ∧
      (z 1 = 2 → 1 - z 0 - z 1 + (z 0 * z 1) * (S - 6 + coeff z) ≤ 0)
    constructor <;> intro h <;> linarith
  · change (z 2 = 1/2 → 0 ≤ -z 2 + S * b + (z 0 * z 2) * coeff z) ∧
      (z 2 = 2 → -z 2 + S * b + (z 0 * z 2) * coeff z ≤ 0)
    constructor <;> intro h <;> linarith [mul_nonneg hj (show 0 ≤ coeff z by linarith)]

private lemma inv_line (b s : ℝ) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    HasDerivAt (fun t : ℝ ↦ (100 + b * t)⁻¹) (-b * ((100 + b * s)⁻¹) ^ 2) s := by
  have hp : 0 < 100 + b * s := by positivity
  convert (((hasDerivAt_id' s).const_mul b).const_add 100).inv hp.ne' using 1
  simp [div_eq_mul_inv, inv_pow]

/-- At capacity and sloughing rate one, attachment rate six and identity growth functions,
there is a rescaled trajectory from `(99/100,1/100,99/100)` with deficit `r=1-w` between
`1/(100+13τ)` and `1/(100+τ/2)` for every `τ ≥ 0`. Both `u` and `1-S` lie between `r/2`
and `2r`. No trajectory is assumed. The limit of the state and the divergence of the
physical-time integral are proved in `critical_orbit_infinite_clock`.

Sources: derived here from Duan and Pilyugin, arXiv:2411.05213v1, Eqs. (6)–(7), to test
the equality case excluded by the strict inequality in the proof of Lemma 4.2. -/
theorem critical_orbit_bounds : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![99/100, 1/100, 99/100] ∧
    ∀ t ≥ 0, HasDerivAt x (rescaledField 1 6 1 id id (x t)) t ∧
      (100 + 13*t)⁻¹ ≤ 1 - x t 2 ∧ 1 - x t 2 ≤ (100 + (1/2)*t)⁻¹ ∧
      (1 - x t 2)/2 ≤ x t 1 ∧ x t 1 ≤ 2*(1 - x t 2) ∧
      (1 - x t 2)/2 ≤ 1 - x t 0 ∧ 1 - x t 0 ≤ 2*(1 - x t 2) := by
  have hC : ContDiff ℝ 1 lifted := by
    apply contDiff_pi.2
    intro i
    fin_cases i <;> dsimp [lifted, coeff] <;> fun_prop
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc low high)) hC.locallyLipschitz.locallyLipschitzOn
  have hlo : low ≤ high := by intro i; fin_cases i <;> norm_num [low, high]
  obtain ⟨z, z₀, box, dz⟩ := exists_forward_solution_in_Icc hlo hK lift_inward 0
    (x₀ := ![1/100, 1, 1]) (by constructor <;> intro i <;> fin_cases i <;> norm_num [low, high])
  let x (s : ℝ) : Fin 3 → ℝ := ![1-z s 0*z s 2, z s 0*z s 1, 1-z s 0]
  refine ⟨x, by dsimp [x]; rw [z₀]; norm_num, ?_⟩
  intro t ht
  have dx : HasDerivAt x (rescaledField 1 6 1 id id (x t)) t := by
    have d := hasDerivAt_pi.mp (dz t ht)
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · convert ((d 0).mul (d 2)).const_sub 1 using 1
      · rfl
      · dsimp [x, lifted, rescaledField, coeff]
        ring
    · convert (d 0).mul (d 1) using 1
      · rfl
      · dsimp [x, lifted, rescaledField, coeff]
        ring
    · convert (d 0).const_sub 1 using 1
      · rfl
      · dsimp [x, lifted, rescaledField, coeff]
        ring
  have dr (s : ℝ) (hs : 0 ≤ s) : HasDerivAt (fun τ ↦ z τ 0) (-coeff (z s) * z s 0 ^ 2) s :=
    hasDerivAt_pi.mp (dz s hs) 0
  have hrlo : (100 + 13*t)⁻¹ ≤ z t 0 := by
    refine ComparisonBounds.le_of_lt_on_eq (fun s hs ↦ inv_line 13 s (by norm_num) hs.1)
      (fun s hs ↦ dr s hs.1) (by rw [z₀]; norm_num) ?_ t ⟨ht, le_rfl⟩
    intro s hs he
    rw [← he]
    have hpos : 0 < ((100 + 13*s)⁻¹)^2 := by have := hs.1; positivity
    exact mul_lt_mul_of_pos_right (by linarith [(kbounds (box s hs.1)).2]) hpos
  have hrhi : z t 0 ≤ (100 + (1/2)*t)⁻¹ := by
    refine ComparisonBounds.le_of_lt_on_eq (fun s hs ↦ dr s hs.1)
      (fun s hs ↦ inv_line (1/2) s (by norm_num) hs.1) (by rw [z₀]; norm_num) ?_ t ⟨ht, le_rfl⟩
    intro s hs he
    rw [he]
    have hpos : 0 < ((100 + (1/2)*s)⁻¹)^2 := by have := hs.1; positivity
    exact mul_lt_mul_of_pos_right (by linarith [(kbounds (box s hs.1)).1]) hpos
  have h0 : 0 ≤ z t 0 := (box t ht).1 0
  have bb (v : ℝ) (hv : 1/2 ≤ v) (hv' : v ≤ 2) : z t 0/2 ≤ z t 0*v ∧ z t 0*v ≤ 2*z t 0 := by
    constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hv h0,
      mul_le_mul_of_nonneg_left hv' h0]
  obtain ⟨hu, hu'⟩ := bb _ ((box t ht).1 1) ((box t ht).2 1)
  obtain ⟨hh, hh'⟩ := bb _ ((box t ht).1 2) ((box t ht).2 2)
  refine ⟨dx, ?_⟩
  simpa [x] using And.intro hrlo (And.intro hrhi (And.intro hu (And.intro hu' (And.intro hh hh'))))

open MeasureTheory

/-- With `c=β=1`, `α=6` and `f(S)=g(S)=S`, an interior initial state `(0.99,0.01,0.99)`
has a rescaled forward trajectory tending to the clogged state `(1,0,1)`, for which the
physical time `∫₀ᵀ (1-w(s)) ds` tends to positive infinity as `T → ∞`. The solution has
a two-sided derivative and `1-w(t) > 0` at every `t ≥ 0`, including `t = 0`.

Sources: counterexample derived here from Duan and Pilyugin, arXiv:2411.05213v1,
Eqs. (6)–(7), at the nonhyperbolic threshold not covered by the proof of Lemma 4.2. -/
theorem critical_orbit_infinite_clock : ∃ x : ℝ → Fin 3 → ℝ, x 0 = ![99/100, 1/100, 99/100] ∧
    (∀ t ≥ 0, HasDerivAt x (rescaledField 1 6 1 id id (x t)) t ∧ 0 < 1 - x t 2) ∧
    Tendsto x atTop (𝓝 ![1, 0, 1]) ∧
    Tendsto (fun t : ℝ ↦ ∫ s in 0..t, 1 - x s 2) atTop atTop := by
  obtain ⟨x, hx, h⟩ := critical_orbit_bounds
  let r (t : ℝ) := 1 - x t 2
  have hpos (t : ℝ) (ht : 0 ≤ t) : 0 < r t :=
    lt_of_lt_of_le (by positivity : 0 < (100 + 13*t)⁻¹) (h t ht).2.1
  have hlin (b : ℝ) (hb : 0 < b) : Tendsto (fun t : ℝ ↦ 100+b*t) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [eventually_ge_atTop ((a-100)/b)] with t ht
    linarith [(div_le_iff₀ hb).mp ht]
  have hr : Tendsto r atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_inv_atTop_zero.comp (hlin (1/2) (by norm_num)))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (hpos t ht).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using (h t ht).2.2.1
  have htwo : Tendsto (fun t ↦ 2*r t) atTop (𝓝 0) := by simpa using hr.const_mul 2
  have hhalf : Tendsto (fun t ↦ r t/2) atTop (𝓝 0) := by simpa using hr.div_const 2
  have hu : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hhalf htwo <;>
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    · exact (h t ht).2.2.2.1
    · exact (h t ht).2.2.2.2.1
  have hS : Tendsto (fun t ↦ 1 - x t 0) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hhalf htwo <;>
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    · exact (h t ht).2.2.2.2.2.1
    · exact (h t ht).2.2.2.2.2.2
  refine ⟨x, hx, fun t ht ↦ ⟨(h t ht).1, hpos t ht⟩, tendsto_pi_nhds.2 ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using hS.const_sub 1
    · exact hu
    · simpa [r] using hr.const_sub 1
  have hder (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt (fun t : ℝ ↦ Real.log (100+13*t)/13) ((100+13*s)⁻¹) s := by
    have hp : (100 + 13*s) ≠ 0 := by positivity
    convert ((((hasDerivAt_id' s).const_mul 13).const_add 100).log hp).div_const 13 using 1
    ring
  have bound (t : ℝ) (ht : 0 ≤ t) :
      (Real.log (100+13*t) - Real.log 100)/13 ≤ ∫ s in 0..t, r s := by
    have ha (s : ℝ) (hs : s ∈ Icc 0 t) : ContinuousAt (fun y : ℝ ↦ (100+13*y)⁻¹) s := by
      fun_prop (disch := have := hs.1; positivity)
    have hi := ContinuousOn.intervalIntegrable_of_Icc (μ := volume) ht
      (fun s hs ↦ (ha s hs).continuousWithinAt)
    have hj : IntervalIntegrable r volume 0 t := ContinuousOn.intervalIntegrable_of_Icc ht
      (fun s hs ↦ ((hasDerivAt_pi.mp (h s hs.1).1 2).const_sub 1).continuousAt.continuousWithinAt)
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hder s ((uIcc_of_le ht) ▸ hs).1) hi
    have hle := intervalIntegral.integral_mono_on ht hi hj (fun s hs ↦ (h s hs.1).2.1)
    rw [he] at hle
    simp only [mul_zero, add_zero] at hle
    linarith
  apply tendsto_atTop.2
  intro a
  filter_upwards [(Real.tendsto_log_atTop.comp (hlin 13 (by norm_num))).eventually_ge_atTop
    (13*a + Real.log 100), eventually_ge_atTop (0 : ℝ)] with t ht ht0
  have hl : 13*a + Real.log 100 ≤ Real.log (100+13*t) := ht
  exact le_trans (by linarith : a ≤ (Real.log (100+13*t) - Real.log 100)/13) (bound t ht0)

end BiofilmChemostat
