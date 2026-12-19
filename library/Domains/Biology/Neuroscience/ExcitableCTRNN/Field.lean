/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import Mathlib.Tactic.Linarith

/-!
# Vertex states of a presynaptic recurrent network

`networkField` accepts a weight matrix, a presynaptic activation and instantaneous external input.
`rampActivation` and `graphWeight` supply the six-parameter family of equations (3) and (8).
The input-free `field` specializes that family as follows.

For a finite nonempty digraph without loops, opposite edges, or transitive directed triangles,
Ashwin and Postlethwaite choose `0 < δ < 1/2`, threshold `1/2`, ramp width parameter `δ/8`,
and self, disconnected, leading and trailing weights `1, 0, 1/2 - δ/2, -1/2 - δ/2`.
In these units time is measured in cell relaxation times. The vertex states are columns of the
weight matrix, not an independently specified list of equilibria. Directed cycles of length three
are permitted.

Source: Ashwin and Postlethwaite, *Excitable networks for finite state computation with continuous
time recurrent neural networks* (2021), equations (1), (3), (5)–(11), (27),
<https://doi.org/10.1007/s00422-021-00895-5>.
-/

@[expose] public section

open Real Filter Set Topology

namespace Domains.Biology.Neuroscience.ExcitableCTRNN

variable {V : Type*}

/-- The combinatorial restrictions (5)–(7): no loops, opposite edges or transitive triangles.
The cyclically oriented triangle satisfies all three. -/
structure Admissible (G : Digraph V) : Prop where
  loop (i : V) : ¬ G.Adj i i
  opposite {i j : V} : G.Adj i j → ¬ G.Adj j i
  triangle {i j k : V} : G.Adj i j → G.Adj i k → ¬ G.Adj j k

/-- Equation (3) at threshold `θ` and positive width `ε`: zero below `θ−2ε`, one above `θ+2ε`,
and affine between these breakpoints. For nonpositive widths this is only a totalized formula. -/
noncomputable def rampActivation (ε θ x : ℝ) : ℝ :=
  max 0 (min 1 ((x - θ) / (4 * ε) + 1 / 2))

/-- For `ε > 0`, equation (3) takes its affine branch on the **closed** interval
`[θ−2ε,θ+2ε]` and is constant on each complementary interval. This activation law involves no
graph or synaptic weights. -/
theorem rampActivation_eq {ε : ℝ} (hε : 0 < ε) (θ x : ℝ) :
    rampActivation ε θ x = if x < θ - 2 * ε then 0 else if θ + 2 * ε < x then 1 else
      (x - θ) / (4 * ε) + 1 / 2 := by
  have hp : 0 < 4 * ε := by linarith
  unfold rampActivation
  split_ifs with h₀ h₁
  · apply max_eq_left
    apply (min_le_right ..).trans
    have h : (x - θ) / (4 * ε) ≤ -(1 / 2) := (div_le_iff₀ hp).2 (by linarith)
    linarith
  · have h : 1 / 2 ≤ (x - θ) / (4 * ε) := (le_div_iff₀ hp).2 (by linarith)
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  · have ha : -(1 / 2) ≤ (x - θ) / (4 * ε) := (le_div_iff₀ hp).2 (by linarith)
    have hb : (x - θ) / (4 * ε) ≤ 1 / 2 := (div_le_iff₀ hp).2 (by linarith)
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Equation (8), with adjacency `i → j` written `G.Adj i j`. Start from the disconnected
weight `wt`; add the diagonal correction `ws−wt`, the `j → i` correction `wp−wt`, and the
`i → j` correction `wm−wt` whenever their respective indicators are one. -/
noncomputable def graphWeight (G : Digraph V) (ws wt wp wm : ℝ) (i j : V) : ℝ := by
  classical
  exact wt + (if i = j then ws - wt else 0) + (if G.Adj j i then wp - wt else 0) +
    (if G.Adj i j then wm - wt else 0)

/-- Equation (1) on finitely many cells: applying the presynaptic activation `φ` to each cell,
weight its output by `W i j`, then add the instantaneous external current `I i` and leak `−y i`.
A time-dependent input uses `I := input t`; the input-free field uses `I := 0`. -/
noncomputable def networkField [Fintype V] (W : V → V → ℝ) (φ : ℝ → ℝ) (I y : V → ℝ)
    (i : V) : ℝ := -y i + ∑ j, W i j * φ (y j) + I i

/-- Presynaptic activation at threshold `1/2` and ramp parameter `δ/8`: the affine branch
clamped to `[0,1]`. Its model range is `0 < δ < 1/2`. -/
noncomputable def activation (δ x : ℝ) : ℝ := rampActivation (δ / 8) (1 / 2) x

/-- At `ε = δ/8`, `θ = 1/2` the affine denominator in the clamped activation is `δ/2`.
The identity is algebraic, including outside the model range `0 < δ < 1/2`. -/
theorem activation_eq (δ x : ℝ) :
    activation δ x = max 0 (min 1 ((x - 1 / 2) / (δ / 2) + 1 / 2)) := by
  rw [activation, rampActivation, show 4 * (δ / 8) = δ / 2 by ring]

/-- The saturated activation takes values between zero and one. -/
theorem activation_mem (δ x : ℝ) : activation δ x ∈ Icc 0 1 :=
  ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩

/-- At positive ramp width the lower plateau includes the lower breakpoint. -/
theorem activation_low {δ x : ℝ} (hd : 0 < δ) (hx : x ≤ 1 / 2 - δ / 4) :
    activation δ x = 0 := by
  rw [activation_eq]
  apply max_eq_left
  apply (min_le_right ..).trans
  have h : (x - 1 / 2) / (δ / 2) ≤ -(1 / 2) :=
    (div_le_iff₀ (half_pos hd)).2 (by linarith)
  linarith

/-- At positive ramp width the upper plateau includes the upper breakpoint. -/
theorem activation_high {δ x : ℝ} (hd : 0 < δ) (hx : 1 / 2 + δ / 4 ≤ x) :
    activation δ x = 1 := by
  have h : 1 / 2 ≤ (x - 1 / 2) / (δ / 2) := (le_div_iff₀ (half_pos hd)).2 (by linarith)
  rw [activation_eq, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- On the closed ramp for positive `δ`, the activation is the affine law of equation (3). -/
theorem activation_ramp {δ x : ℝ} (hd : 0 < δ)
    (hx : x ∈ Icc (1 / 2 - δ / 4) (1 / 2 + δ / 4)) :
    activation δ x = (x - 1 / 2) / (δ / 2) + 1 / 2 := by
  have h₀ : -(1 / 2) ≤ (x - 1 / 2) / (δ / 2) :=
    (le_div_iff₀ (half_pos hd)).2 (by linarith [hx.1])
  have h₁ : (x - 1 / 2) / (δ / 2) ≤ 1 / 2 :=
    (div_le_iff₀ (half_pos hd)).2 (by linarith [hx.2])
  rw [activation_eq, min_eq_right (by linarith), max_eq_right (by linarith)]

/-- Weight from presynaptic cell `j` to cell `i`: specialize (8) to `wₜ=0`, `wₛ=1`,
`wₚ=1/2−δ/2`, `wₘ=−1/2−δ/2`. `G.Adj i j` means an edge **from** `i` **to** `j`. -/
noncomputable def weight (G : Digraph V) (δ : ℝ) (i j : V) : ℝ :=
  graphWeight G 1 0 (1 / 2 - δ / 2) (-1 / 2 - δ / 2) i j

/-- With disconnected weight zero, the weight specialization of (9)–(10) is the sum of a
unit diagonal, the leading weight for `j → i`, and the trailing weight for `i → j`.
This identity also holds without graph restrictions or a bound on `δ`. -/
theorem weight_eq (G : Digraph V) (δ : ℝ) (i j : V) [DecidableEq V] [DecidableRel G.Adj] :
    weight G δ i j = (if i = j then 1 else 0) +
      (if G.Adj j i then 1 / 2 - δ / 2 else 0) + (if G.Adj i j then -1 / 2 - δ / 2 else 0) := by
  simp [weight, graphWeight]

/-- State assigned to vertex `k`, the `k`th column of the prescribed weight matrix. -/
noncomputable def column (G : Digraph V) (δ : ℝ) (k : V) : V → ℝ := fun i ↦ weight G δ i k

/-- Zero-input specialization of `networkField` with `ε=δ/8`, `θ=1/2` and weights
`(ws,wt,wp,wm)=(1,0,1/2−δ/2,−1/2−δ/2)`. The formula is defined for any finite digraph; the
edge construction uses `0 < δ < 1/2` and forbids loops, opposite edges and transitive triangles. -/
noncomputable def field [Fintype V] (G : Digraph V) (δ : ℝ) (y : V → ℝ) (i : V) : ℝ :=
  networkField (weight G δ) (activation δ) 0 y i

/-- At zero input the specialized field has only the unit leak and weighted presynaptic sum.
This identity is valid for any finite digraph and real `δ`. -/
theorem field_apply [Fintype V] (G : Digraph V) (δ : ℝ) (y : V → ℝ) (i : V) :
    field G δ y i = -y i + ∑ j, weight G δ i j * activation δ (y j) := by
  simp [field, networkField]

/-- Each vertex column has value `1` at its own coordinate when the graph has no loops,
opposite edges or transitive triangles. This weight identity does not require a bound on `δ`. -/
@[simp] theorem column_self {G : Digraph V} (hG : Admissible G) (δ : ℝ) (k : V) :
    column G δ k k = 1 := by simp [column, weight, graphWeight, hG.loop]

/-- On a digraph without loops, opposite edges or transitive triangles, every off-diagonal
entry is at most the leading weight `1/2−δ/2` for `δ < 1/2`, in particular for `0 < δ < 1/2`. -/
theorem column_off_le {G : Digraph V} (hG : Admissible G) {δ : ℝ} (hd : δ < 1 / 2)
    {i k : V} (hi : i ≠ k) : column G δ k i ≤ 1 / 2 - δ / 2 := by
  classical
  by_cases hk : G.Adj k i
  · simp [column, weight, graphWeight, hi, hk, hG.opposite hk]
  · by_cases hik : G.Adj i k <;> simp [column, weight, graphWeight, hi, hk, hik] <;> linarith

/-- For `0 < δ < 1/2` on a loopless digraph without opposite edges or transitive triangles,
the columns of the explicit weight matrix label distinct states. -/
theorem column_injective {G : Digraph V} (hG : Admissible G) {δ : ℝ}
    (hd : 0 < δ) (hδ : δ < 1 / 2) : Function.Injective (column G δ) := by
  intro i j he
  by_contra hn
  have h := congrFun he i
  rw [column_self hG] at h
  linarith [column_off_le hG hδ hn]

private theorem sum_one_active [Fintype V] (G : Digraph V) (δ : ℝ) (k : V) (y : V → ℝ)
    (hon : activation δ (y k) = 1) (hoff : ∀ i, i ≠ k → activation δ (y i) = 0) (i : V) :
    field G δ y i = -y i + column G δ k i := by
  classical
  rw [field_apply, Finset.sum_eq_single k]
  · simp [hon, column]
  · intro j _ hj
    simp [hoff j hj]
  · simp

/-- On a finite admissible digraph with `0 < δ < 1/2`, if `y` is coordinatewise strictly within
`δ/8` of column `k`, the field at `y` is `-y + column G δ k`. -/
private theorem field_eq_of_near [Fintype V] {G : Digraph V} (hG : Admissible G) {δ : ℝ}
    (hd : 0 < δ) (hδ : δ < 1 / 2) (k : V) (y : V → ℝ) (hy : ∀ j, |y j - column G δ k j| < δ / 8)
    (i : V) : field G δ y i = -y i + column G δ k i := by
  apply sum_one_active G δ k y
  · exact activation_high hd (by linarith [(abs_lt.mp (hy k)).1, column_self hG δ k])
  · exact fun j hj ↦ activation_low hd (by linarith [(abs_lt.mp (hy j)).2, column_off_le hG hδ hj])

/-- For `0 < δ < 1/2` on a finite loopless digraph without opposite edges or transitive triangles,
each column of the explicit weights is an equilibrium of the input-free presynaptic field. -/
theorem field_column [Fintype V] {G : Digraph V} (hG : Admissible G) {δ : ℝ}
    (hd : 0 < δ) (hδ : δ < 1 / 2) (k : V) : field G δ (column G δ k) = 0 := by
  funext i
  simpa using field_eq_of_near hG hd hδ k (column G δ k)
    (fun _ ↦ by rw [sub_self, abs_zero]; positivity) i

/-- A global Lipschitz bound for the scalar clamped affine activation. This bound also holds
outside the model range `0 < δ < 1/2`, with division by zero interpreted as zero. -/
theorem activation_lipschitz (δ : ℝ) : LipschitzWith (|1 / (δ / 2)|).toNNReal (activation δ) := by
  rw [show activation δ = fun x ↦ _ from funext (activation_eq δ)]
  apply LipschitzWith.const_max
  apply LipschitzWith.const_min
  apply LipschitzWith.of_dist_le'
  intro a b
  rw [Real.dist_eq, Real.dist_eq, ← abs_mul]
  apply le_of_eq
  congr 1
  ring

/-- For any finite digraph and real `δ`, the input-free specialized field is globally Lipschitz.
In particular this applies to the edge trajectories at `0 < δ < 1/2` on graphs without loops,
opposite edges or transitive triangles, so forward uniqueness applies to the kick. -/
theorem field_lipschitz [Fintype V] (G : Digraph V) (δ : ℝ) :
    ∃ K, LipschitzWith K (field G δ) := by
  classical
  let A : (V → ℝ) →L[ℝ] (V → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' (weight G δ))
  let ψ (x : V → ℝ) (i : V) := activation δ (x i)
  have hψ : LipschitzWith (|1 / (δ / 2)|).toNNReal ψ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (by positivity)).2
    intro i
    exact ((activation_lipschitz δ).dist_le_mul (x i) (y i)).trans
      (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y i) (by positivity))
  rw [show field G δ = _ from funext fun y ↦ funext (field_apply G δ y)]
  exact ⟨_, (LipschitzWith.id (α := V → ℝ)).neg.add (A.lipschitzWith.comp hψ)⟩

open MathlibExt.Biology.Biophysics.CompartmentKinetics
  (amount amount_eq_of_ne_zero hasDerivAt_amount)

/-- On a finite nonempty loopless digraph without opposite edges or transitive directed triangles,
use `0 < δ < 1/2` and the explicit weights and ramp of (9)–(10). Every point of the Euclidean
`δ/8`-ball about a column has a forward solution. Every such solution contracts toward that
column by exactly `exp (-t)` in Euclidean distance at time `t ≥ 0`. -/
theorem column_exponentially_stable [Fintype V] {G : Digraph V} (hG : Admissible G) {δ : ℝ}
    (hd : 0 < δ) (hδ : δ < 1 / 2) (k : V) (x : V → ℝ)
    (hx : WithLp.toLp 2 x ∈ Metric.ball (WithLp.toLp 2 (column G δ k)) (δ / 8)) :
    (∃ y : ℝ → V → ℝ, y 0 = x ∧ IsIntegralCurveOn y (fun _ ↦ field G δ) (Ici 0)) ∧
    ∀ y : ℝ → V → ℝ, y 0 = x → IsIntegralCurveOn y (fun _ ↦ field G δ) (Ici 0) →
      ∀ t, 0 ≤ t → dist (WithLp.toLp 2 (y t)) (WithLp.toLp 2 (column G δ k)) =
        exp (-t) * dist (WithLp.toLp 2 x) (WithLp.toLp 2 (column G δ k)) := by
  let c := column G δ k
  let z (t : ℝ) (i : V) := amount 1 (c i) (x i) t
  have hz0 : z 0 = x := by ext i; simp [z]
  have form (t : ℝ) : z t - c = exp (-t) • (x - c) := by
    ext i
    simp [z, amount_eq_of_ne_zero one_ne_zero, Pi.smul_apply, smul_eq_mul]
    ring
  have distance (t : ℝ) : dist (WithLp.toLp 2 (z t)) (WithLp.toLp 2 c) =
      exp (-t) * dist (WithLp.toLp 2 x) (WithLp.toLp 2 c) := by
    rw [dist_eq_norm, ← WithLp.toLp_sub, form, WithLp.toLp_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (exp_pos _), dist_eq_norm, WithLp.toLp_sub]
  have hcurve : IsIntegralCurveOn z (fun _ ↦ field G δ) (Ici 0) := by
    intro t ht
    have near (i : V) : |z t i - c i| < δ / 8 := by
      have h := PiLp.dist_apply_le (WithLp.toLp 2 (z t)) (WithLp.toLp 2 c) i
      rw [distance] at h
      exact lt_of_le_of_lt (h.trans <| mul_le_of_le_one_left dist_nonneg
        (exp_le_one_iff.mpr (neg_nonpos.mpr ht))) hx
    apply hasDerivWithinAt_pi.mpr
    intro i
    change HasDerivWithinAt _ (field G δ (z t) i) _ _
    rw [field_eq_of_near hG hd hδ k (z t) near i]
    apply (hasDerivAt_amount 1 (c i) (x i) t).hasDerivWithinAt.congr_deriv
    change c i - 1 * z t i = -z t i + c i
    ring
  refine ⟨⟨z, hz0, hcurve⟩, ?_⟩
  intro y hy hsol t ht
  obtain ⟨K, hK⟩ := field_lipschitz G δ
  have sub : Icc 0 t ⊆ Ici 0 := fun _ hr ↦ hr.1
  have he := ODE_solution_unique (v := fun _ ↦ field G δ) (fun _ ↦ hK)
    (hsol.continuousOn.mono sub)
    (fun r hr ↦ (hsol r hr.1).mono (Ici_subset_Ici.mpr hr.1))
    (hcurve.continuousOn.mono sub)
    (fun r hr ↦ (hcurve r hr.1).mono (Ici_subset_Ici.mpr hr.1)) (hy.trans hz0.symm)
  rw [he ⟨ht, le_rfl⟩]
  exact distance t

end Domains.Biology.Neuroscience.ExcitableCTRNN
