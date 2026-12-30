/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Free boundaries in impulse harvesting

Write `K` for the primitive of the marginal harvest revenue, `R` for the resolvent of
`Θ = h + ℒK`, and `ψ` for the increasing discounted harmonic function. Subtracting `K`
from the value candidate makes the intervention branch constant. The lemmas below use only
those properties of the diffusion data needed for each deterministic step.
-/

@[expose] public section

namespace ImpulseHarvesting

open Filter Set
open scoped Topology

/-- The discounted diffusion generator at `x` is `σ(x)² f''(x)/2 + b(x) f'(x) − r(x) f(x)`.
The differential-operator interpretation uses twice differentiability at `x`; `deriv` is total.

Sources: Liu and Zervos, arXiv:2403.17875v2, (9). -/
noncomputable def generator (b σ r f : ℝ → ℝ) (x : ℝ) : ℝ :=
  σ x ^ 2 / 2 * deriv (deriv f) x + b x * deriv f x - r x * f x

/-- The smooth-fit slope `q(x) = R'(x)/ψ'(x)`, for a resolvent `R` and a harmonic function
`ψ`. The quotient uses the actual derivatives when they exist and `ψ'(x) ≠ 0`; division by
zero in this expression gives zero.

Sources: Liu and Zervos, arXiv:2403.17875v2, (69)–(70). -/
noncomputable def slope (R ψ : ℝ → ℝ) (x : ℝ) : ℝ := deriv R x / deriv ψ x

/-- The continuation value less the harvest primitive, `Dβ(x) = R(x) − q(β) ψ(x)`.
Here `q(β)` is the ratio of the derivatives of `R` and `ψ` at the upper threshold.

Sources: Liu and Zervos, arXiv:2403.17875v2, (69). -/
noncomputable def surplus (R ψ : ℝ → ℝ) (β x : ℝ) : ℝ := R x - slope R ψ β * ψ x

/-- An interior harvesting band at cost `c` has `0 < γ < β`, equal derivative ratios at the
two ends, and `Dβ(β) − Dβ(γ) = −c`. At equal ratios this last difference is `G(β) − G(γ)`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (28), (70)–(71). -/
noncomputable def IsFittedBand (R ψ : ℝ → ℝ) (c γ β : ℝ) : Prop :=
  0 < γ ∧ γ < β ∧ slope R ψ γ = slope R ψ β ∧ surplus R ψ β β - surplus R ψ β γ = -c

/-- The fitted value candidate, written `K(x) + Dβ(min(x,β))`, with `K` the harvest
primitive. Below the upper threshold it uses the continuation formula; above it only the
primitive changes. No optimality or fitting condition is imposed by this definition.

Sources: Liu and Zervos, arXiv:2403.17875v2, (62), (69), (82). -/
noncomputable def candidate (K R ψ : ℝ → ℝ) (β x : ℝ) : ℝ :=
  K x + surplus R ψ β (min x β)

/-- The candidate at `x` equals its value at `γ`, plus `K(x) − K(γ)` less the fee.

* The band satisfies `0 < γ < β`, `q(γ) = q(β)`, and `Dβ(β) − Dβ(γ) = −c`.
* The initial stock satisfies `β ≤ x`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (62), (70), (82). -/
theorem candidate_reset {K R ψ : ℝ → ℝ} {c γ β x : ℝ}
    (hband : IsFittedBand R ψ c γ β) (hx : β ≤ x) :
    candidate K R ψ β x = candidate K R ψ β γ + (K x - K γ) - c := by
  simp only [candidate, min_eq_right hx, min_eq_left hband.2.1.le]
  linarith [hband.2.2.2]

private theorem surplus_hasDerivAt {R ψ : ℝ → ℝ} {β x : ℝ}
    (hR : DifferentiableAt ℝ R x) (hψ : DifferentiableAt ℝ ψ x) :
    HasDerivAt (surplus R ψ β) (deriv R x - slope R ψ β * deriv ψ x) x :=
  hR.hasDerivAt.sub (hψ.hasDerivAt.const_mul _)

/-- At the reset, `w'(γ) = kγ` holds exactly when `q(γ) = q(β)`.

* `γ < β`.
* `K` has derivative `kγ` at `γ`.
* `R` is differentiable at `γ`.
* `ψ` is differentiable at `γ`.
* `ψ'(γ) ≠ 0`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (65), (69)–(70). -/
theorem reset_derivative_iff {K R ψ : ℝ → ℝ} {γ β kγ : ℝ} (hγβ : γ < β)
    (hK : HasDerivAt K kγ γ) (hR : DifferentiableAt ℝ R γ) (hψ : DifferentiableAt ℝ ψ γ)
    (hne : deriv ψ γ ≠ 0) :
    HasDerivAt (candidate K R ψ β) kγ γ ↔ slope R ψ γ = slope R ψ β := by
  have he : candidate K R ψ β =ᶠ[𝓝 γ] fun x ↦ K x + surplus R ψ β x := by
    filter_upwards [gt_mem_nhds hγβ] with x hx
    simp [candidate, min_eq_left hx.le]
  have hd := ((hK.add (surplus_hasDerivAt (β := β) hR hψ)).congr_of_eventuallyEq he)
  constructor
  · intro h
    apply (div_eq_iff hne).2
    linarith [hd.unique h]
  · intro h
    have hh := (div_eq_iff hne).1 h
    simpa only [hh, sub_self, add_zero] using hd

/-- The two free-boundary equations are equivalent to the marginal condition at the reset
and the value-matching condition at the trigger, for a real fixed fee `c`.

* `0 < γ`.
* `γ < β`.
* `K` has derivative `kγ` at `γ`.
* `R` is differentiable at `γ`.
* `ψ` is differentiable at `γ`.
* `ψ'(γ) ≠ 0`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (62), (64)–(65), (69)–(71). -/
theorem fittedBand_iff_matching {K R ψ : ℝ → ℝ} {c γ β kγ : ℝ} (hg : 0 < γ) (hgb : γ < β)
    (hK : HasDerivAt K kγ γ) (hR : DifferentiableAt ℝ R γ) (hψ : DifferentiableAt ℝ ψ γ)
    (hne : deriv ψ γ ≠ 0) :
    IsFittedBand R ψ c γ β ↔ HasDerivAt (candidate K R ψ β) kγ γ ∧
      candidate K R ψ β β = candidate K R ψ β γ + (K β - K γ) - c := by
  rw [reset_derivative_iff hgb hK hR hψ hne]
  constructor
  · intro h
    exact ⟨h.2.2.1, candidate_reset h le_rfl⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hg, hgb, hs, ?_⟩
    simp only [candidate, min_self, min_eq_left hgb.le] at hm
    linarith

/-- The candidate has the two-sided derivative `kβ` at the splice.

* `K` has derivative `kβ` at `β`.
* `R` is differentiable at `β`.
* `ψ` is differentiable at `β`.
* `ψ'(β) ≠ 0`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (63), (69), Lemma 7. -/
theorem candidate_smoothFit {K R ψ : ℝ → ℝ} {β kβ : ℝ} (hK : HasDerivAt K kβ β)
    (hR : DifferentiableAt ℝ R β) (hψ : DifferentiableAt ℝ ψ β) (hne : deriv ψ β ≠ 0) :
    HasDerivAt (candidate K R ψ β) kβ β := by
  have hd : HasDerivAt (surplus R ψ β) 0 β := by
    simpa [slope, hne] using (surplus_hasDerivAt (β := β) hR hψ)
  let f := fun x ↦ surplus R ψ β (min x β)
  have hl : HasDerivWithinAt f 0 (Iic β) β :=
    hd.hasDerivWithinAt.congr_of_mem (fun x hx ↦ by simp [f, min_eq_left hx]) le_rfl
  have hr : HasDerivWithinAt f 0 (Ici β) β :=
    (hasDerivAt_const β (surplus R ψ β β)).hasDerivWithinAt.congr_of_mem
      (fun x hx ↦ by simp [f, min_eq_right hx]) le_rfl
  have hf : HasDerivAt f 0 β := by simpa [Iic_union_Ici] using hl.union hr
  rw [show candidate K R ψ β = K + f by funext y; rfl]
  simpa only [add_zero] using hK.add hf

/-- From below the trigger, the *derivative* of the candidate tends to the marginal revenue.
This is a limit of derivatives, rather than just the derivative of the candidate at the splice.

* The primitive `K` is `C¹` at `β`.
* `K` has derivative `kβ` at `β`.
* The resolvent `R` is `C¹` at `β`.
* The harmonic function `ψ` is `C¹` at `β`.
* `ψ'(β) ≠ 0`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (63), (69), Lemma 7. -/
theorem tendsto_deriv_candidate_left {K R ψ : ℝ → ℝ} {β kβ : ℝ} (hK : ContDiffAt ℝ 1 K β)
    (hk : HasDerivAt K kβ β) (hR : ContDiffAt ℝ 1 R β) (hψ : ContDiffAt ℝ 1 ψ β)
    (hne : deriv ψ β ≠ 0) : Tendsto (deriv (candidate K R ψ β)) (𝓝[<] β) (𝓝 kβ) := by
  let f := fun x ↦ K x + (R x - slope R ψ β * ψ x)
  have hreg : ContDiffAt ℝ 1 f β := hK.add (hR.sub (contDiffAt_const.mul hψ))
  have hcont : ContinuousAt (deriv f) β :=
    (hreg.derivWithin (m := 0) (by simp)).continuousAt
  have hdf : deriv f β = kβ := by
    have hd : HasDerivAt (surplus R ψ β) 0 β := by
      simpa [slope, hne] using
        (surplus_hasDerivAt (β := β) hR.differentiableAt_one hψ.differentiableAt_one)
    rw [show f = K + surplus R ψ β by funext y; rfl]
    simpa only [add_zero] using (hk.add hd).deriv
  have he : deriv (candidate K R ψ β) =ᶠ[𝓝[<] β] deriv f := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [gt_mem_nhds (show y < β from hy)] with z hz
    simp [candidate, f, surplus, min_eq_left hz.le]
  rw [← hdf]
  exact hcont.continuousWithinAt.tendsto.congr' he.symm

/-- The explicit renewal payoff equals the candidate. This is algebraic: it does not
assert that a stochastic payoff has the renewal representation.

* The band satisfies `0 < γ < β`, `q(γ) = q(β)`, and `Dβ(β) − Dβ(γ) = −c`.
* `x ≤ β`.
* `ψ(β) ≠ ψ(γ)`.
* `Rh(γ) = R(γ) + K(γ) − Kinf ψ(γ)`.
* `Rh(β) = R(β) + K(β) − Kinf ψ(β)`.
* `Rh(x) = R(x) + K(x) − Kinf ψ(x)`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (67), (82), (95). -/
theorem renewal_eq_candidate {K R Rh ψ : ℝ → ℝ} {c γ β x Kinf : ℝ}
    (hband : IsFittedBand R ψ c γ β) (hx : x ≤ β) (hne : ψ β ≠ ψ γ)
    (hγ : Rh γ = R γ + K γ - Kinf * ψ γ) (hβ : Rh β = R β + K β - Kinf * ψ β)
    (hxx : Rh x = R x + K x - Kinf * ψ x) :
    Rh x + ψ x / (ψ β - ψ γ) * (Rh γ - Rh β + (K β - K γ) - c) =
      candidate K R ψ β x := by
  have hcost := hband.2.2.2
  simp only [surplus] at hcost
  rw [hγ, hβ, hxx, candidate, min_eq_left hx]
  unfold surplus
  field_simp [sub_ne_zero.mpr hne]
  linear_combination (norm := ring_nf) -(ψ x) * hcost

/-- Harvesting from `x` down to `u` does not improve the candidate after the fee.

* `0 ≤ c`.
* The band satisfies `0 < γ < β`, `q(γ) = q(β)`, and `Dβ(β) − Dβ(γ) = −c`.
* The post-harvest stock is strictly positive.
* `u ≤ x`.
* `Dβ` is nondecreasing on `(0,γ]`.
* `Dβ` is nonincreasing on `[γ,β]`.

Sources: Liu and Zervos, arXiv:2403.17875v2, Lemma 7, (72), (83). -/
theorem candidate_impulse_le {K R ψ : ℝ → ℝ} {c γ β u x : ℝ} (hc : 0 ≤ c)
    (hband : IsFittedBand R ψ c γ β) (hu : 0 < u) (hux : u ≤ x)
    (hinc : MonotoneOn (surplus R ψ β) (Ioc 0 γ))
    (hdec : AntitoneOn (surplus R ψ β) (Icc γ β)) :
    candidate K R ψ β u + (K x - K u) - c ≤ candidate K R ψ β x := by
  let D := surplus R ψ β
  have hg := hband.1
  have hb := hband.2.1.le
  have hu' := lt_min hu (hg.trans_le hb)
  have hux' : min u β ≤ min x β := min_le_min_right β hux
  have hs : D (min u β) - D (min x β) ≤ c := by
    by_cases hxγ : min x β ≤ γ
    · have h := hinc ⟨hu', hux'.trans hxγ⟩ ⟨hu'.trans_le hux', hxγ⟩ hux'
      dsimp [D]; linarith
    · have hright := hdec ⟨le_of_not_ge hxγ, min_le_right x β⟩ ⟨hb, le_rfl⟩ (min_le_right x β)
      have hleft : D (min u β) ≤ D γ := by
        rcases le_total (min u β) γ with h | h
        · exact hinc ⟨hu', h⟩ ⟨hg, le_rfl⟩ h
        · exact hdec ⟨le_rfl, hb⟩ ⟨h, min_le_right u β⟩ h
      change D β ≤ D (min x β) at hright
      have hgap : D β - D γ = -c := hband.2.2.2
      linarith
  unfold candidate
  change surplus R ψ β (min u β) - surplus R ψ β (min x β) ≤ c at hs
  linarith

/-- The surplus is nondecreasing on `(0,γ]` and nonincreasing on `[γ,β]`.

* `γ > 0`.
* `R` is differentiable at every positive stock.
* `ψ` is differentiable at every positive stock.
* `ψ' > 0` there.
* `q(x) ≥ q(β)` on `(0,γ]`.
* `q(x) ≤ q(β)` on `[γ,β]`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (69), (72), proof of Lemma 7. -/
theorem surplus_monotonicity {R ψ : ℝ → ℝ} {γ β : ℝ} (hγ : 0 < γ)
    (hR : ∀ x > 0, DifferentiableAt ℝ R x) (hψ : ∀ x > 0, DifferentiableAt ℝ ψ x)
    (hpos : ∀ x > 0, 0 < deriv ψ x)
    (hlo : ∀ x ∈ Ioc 0 γ, slope R ψ β ≤ slope R ψ x)
    (hhi : ∀ x ∈ Icc γ β, slope R ψ x ≤ slope R ψ β) :
    MonotoneOn (surplus R ψ β) (Ioc 0 γ) ∧ AntitoneOn (surplus R ψ β) (Icc γ β) := by
  have hd (x : ℝ) (hx : 0 < x) := surplus_hasDerivAt (β := β) (hR x hx) (hψ x hx)
  constructor
  · apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 γ)
    · exact fun x hx ↦ (hd x hx.1).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ioc 0 γ := interior_subset hx
      rw [(hd x hx'.1).deriv, sub_nonneg]
      exact (le_div_iff₀ (hpos x hx'.1)).mp (hlo x hx')
  · apply antitoneOn_of_deriv_nonpos (convex_Icc γ β)
    · exact fun x hx ↦ (hd x (hγ.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx ↦
        (hd x (hγ.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Icc γ β := interior_subset hx
      rw [(hd x (hγ.trans_le hx'.1)).deriv, sub_nonpos]
      exact (div_le_iff₀ (hpos x (hγ.trans_le hx'.1))).mp (hhi x hx')

/-- Below the trigger the candidate solves the continuation ODE `ℒw + h = 0`.

* `0 < x < β`.
* `Rh = R + K − Kinf ψ` on `(0,β)`.
* `Rh` is differentiable on that open interval and its derivative is differentiable at `x`.
* `ψ` is differentiable on that open interval and its derivative is differentiable at `x`.
* `ℒRh(x) + h(x) = 0`.
* `ℒψ(x) = 0`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (61), (66)–(69). -/
theorem candidate_generator_below {b σ r h K R Rh ψ : ℝ → ℝ} {Kinf β x : ℝ}
    (hx : 0 < x) (hxβ : x < β)
    (hrep : ∀ y ∈ Ioo 0 β, Rh y = R y + K y - Kinf * ψ y)
    (hRh : ∀ y ∈ Ioo 0 β, DifferentiableAt ℝ Rh y) (hRh' : DifferentiableAt ℝ (deriv Rh) x)
    (hψ : ∀ y ∈ Ioo 0 β, DifferentiableAt ℝ ψ y) (hψ' : DifferentiableAt ℝ (deriv ψ) x)
    (hres : generator b σ r Rh x + h x = 0) (hharm : generator b σ r ψ x = 0) :
    generator b σ r (candidate K R ψ β) x + h x = 0 := by
  let A := Kinf - slope R ψ β
  have he : candidate K R ψ β =ᶠ[𝓝 x] fun y ↦ Rh y + A * ψ y := by
    filter_upwards [Ioo_mem_nhds hx hxβ] with y hy
    rw [candidate, min_eq_left hy.2.le, hrep y hy, surplus]
    dsimp [A]
    ring
  have hd : deriv (candidate K R ψ β) =ᶠ[𝓝 x] fun y ↦ deriv Rh y + A * deriv ψ y := by
    filter_upwards [he.deriv, Ioo_mem_nhds hx hxβ] with y hy hyI
    rw [hy, deriv_fun_add (hRh y hyI) ((hψ y hyI).const_mul A), deriv_const_mul_field]
  unfold generator at *
  rw [hd.deriv_eq, deriv_fun_add hRh' (hψ'.const_mul A), deriv_const_mul_field,
    hd.eq_of_nhds, he.eq_of_nhds]
  linear_combination hres + A * hharm

/-- The generator residual is `Θ(x) − r(x)Dβ(β)`, where `Θ = h + ℒK`.

* `β < x`; no second derivative at the splice is asserted.

Sources: Liu and Zervos, arXiv:2403.17875v2, (19), (85). -/
theorem candidate_generator_above (b σ r h K R ψ : ℝ → ℝ) {β x : ℝ} (hx : β < x) :
    generator b σ r (candidate K R ψ β) x + h x =
      h x + generator b σ r K x - r x * surplus R ψ β β := by
  have he : candidate K R ψ β =ᶠ[𝓝 x] fun y ↦ K y + surplus R ψ β β := by
    filter_upwards [lt_mem_nhds hx] with y hy
    simp [candidate, min_eq_right hy.le]
  simp only [generator, he.deriv_eq, he.deriv.deriv_eq, deriv_add_const', candidate,
    min_eq_right hx.le]
  ring

/-- The candidate is bounded from below on positive stocks.

* The running resolvent is bounded below on `(0,β)`.
* The primitive `K` is bounded below on `[β,∞)`.
* `Rh = R + K − Kinf ψ` on `(0,β)`.
* `0 ≤ ψ(x) ≤ ψ(β)` on `(0,β)`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (67), (82), Lemmas 1(i) and 7. -/
theorem candidate_bddBelow {K R Rh ψ : ℝ → ℝ} {Kinf β : ℝ}
    (hRh : BddBelow (Rh '' Ioo 0 β)) (hK : BddBelow (K '' Ici β))
    (hrep : ∀ y ∈ Ioo 0 β, Rh y = R y + K y - Kinf * ψ y)
    (hψ : ∀ y ∈ Ioo 0 β, 0 ≤ ψ y ∧ ψ y ≤ ψ β) :
    BddBelow (candidate K R ψ β '' Ioi 0) := by
  obtain ⟨L, hL⟩ := hRh
  obtain ⟨M, hM⟩ := hK
  let A := Kinf - slope R ψ β
  refine ⟨min (L - |A| * |ψ β|) (M + surplus R ψ β β), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rcases lt_or_ge x β with hlt | hge
  · have hi : x ∈ Ioo 0 β := ⟨hx, hlt⟩
    have hbound := hL (mem_image_of_mem Rh hi)
    have h := hψ x hi
    have hm : |A * ψ x| ≤ |A| * |ψ β| := by
      rw [abs_mul, abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
      exact mul_le_mul_of_nonneg_left h.2 (abs_nonneg A)
    apply (min_le_left _ _).trans
    rw [show candidate K R ψ β x = Rh x + A * ψ x by
      rw [candidate, min_eq_left hlt.le, hrep x hi, surplus]; dsimp [A]; ring]
    linarith [neg_abs_le (A * ψ x)]
  · apply (min_le_right _ _).trans
    rw [candidate, min_eq_right hge]
    exact add_le_add_left (hM (mem_image_of_mem K (show x ∈ Ici β from hge))) _

/-- The maximum of the generator residual and the best net impulse gain is zero. The
supremum ranges over `0 < u ≤ x`: `u` is the post-intervention stock, not the harvest size.

* `0 ≤ c`.
* The band satisfies `0 < γ < β`, `q(γ) = q(β)`, and `Dβ(β) − Dβ(γ) = −c`.
* `x > 0`.
* `x ≠ β`.
* `Dβ` is nondecreasing on `(0,γ]`.
* `Dβ` is nonincreasing on `[γ,β]`.
* `ℒw(x) + h(x) = 0` if `x < β`.
* `h(x) + ℒK(x) ≤ r(x)Dβ(β)` if `β < x`.

Sources: Liu and Zervos, arXiv:2403.17875v2, (60)–(62), (83)–(85). -/
theorem candidate_qvi {b σ r h K R ψ : ℝ → ℝ} {c γ β x : ℝ} (hc : 0 ≤ c)
    (hband : IsFittedBand R ψ c γ β) (hx : 0 < x) (hxβ : x ≠ β)
    (hinc : MonotoneOn (surplus R ψ β) (Ioc 0 γ))
    (hdec : AntitoneOn (surplus R ψ β) (Icc γ β))
    (hw : x < β → generator b σ r (candidate K R ψ β) x + h x = 0)
    (hΘ : β < x → h x + generator b σ r K x ≤ r x * surplus R ψ β β) :
    let w := candidate K R ψ β
    max (generator b σ r w x + h x)
      (sSup ((fun u ↦ w u + (K x - K u) - c - w x) '' Ioc 0 x)) = 0 := by
  let w := candidate K R ψ β
  let S := (fun u ↦ w u + (K x - K u) - c - w x) '' Ioc 0 x
  change max (generator b σ r w x + h x) (sSup S) = 0
  have hb : ∀ z ∈ S, z ≤ 0 := by
    rintro _ ⟨u, hu, rfl⟩
    exact sub_nonpos.mpr (candidate_impulse_le hc hband hu.1 hu.2 hinc hdec)
  have hs : sSup S ≤ 0 := csSup_le ⟨_, x, ⟨hx, le_rfl⟩, rfl⟩ hb
  rcases lt_or_gt_of_ne hxβ with hlt | hgt
  · change max (generator b σ r (candidate K R ψ β) x + h x) (sSup S) = 0
    rw [hw hlt, max_eq_left hs]
  · have hzero : (0 : ℝ) ∈ S := by
      refine ⟨γ, ⟨hband.1, (hband.2.1.trans hgt).le⟩, ?_⟩
      exact sub_eq_zero.mpr (candidate_reset hband hgt.le).symm
    have hs' := le_antisymm hs (le_csSup ⟨0, hb⟩ hzero)
    rw [hs', max_eq_right]
    rw [candidate_generator_above b σ r h K R ψ hgt]
    linarith [hΘ hgt]

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The stock immediately before time `t` is the left limit of its path for `t > 0` and the
specified pre-initial stock `x` at `t = 0`. For the cumulative harvest the pre-initial value
is zero. Left limits are used on càdlàg paths.

Sources: Liu and Zervos, arXiv:2403.17875v2, (1)–(3), (48). -/
noncomputable def preValue (x : ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t = 0 then x else Function.leftLim (X · ω) t

/-- The discount multiplier at time `t` along `X` is the exponential of minus the integral
of `r(X)` from zero to `t`. On compact time intervals the discount rate in the model is
bounded and continuous and the path is càdlàg.

Sources: Liu and Zervos, arXiv:2403.17875v2, (3). -/
noncomputable def discount (r : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..t, r (X s.toNNReal ω)))

/-- A positive nonexplosive strong solution on the given filtered space is adapted, has
almost surely positive càdlàg paths with continuous `X + ζ`, and satisfies the integral
SDE at every deterministic horizon in probability. Specifically, the left-point Itô sums
of `σ(X)` against `W` on `n` equal subintervals of `[0,t]` converge in probability to
`X(t) − x + ζ(t) − ∫ b(X)`. This local formulation does not assume global square
integrability of `σ(X)`. At time zero it includes any initial harvest.

Sources: Liu and Zervos, arXiv:2403.17875v2, (1), (4), Definition 1; Protter,
*Stochastic Integration and Differential Equations*, 2nd ed., Chapter II, Theorem 21. -/
noncomputable def IsStockSolution (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (W : ℝ≥0 → Ω → ℝ) (b σ : ℝ → ℝ) (x : ℝ) (ζ X : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F X ∧ (∀ᵐ ω ∂P, IsCadlag (X · ω) ∧ (∀ t, 0 < X t ω) ∧
    Continuous (fun t ↦ X t ω + ζ t ω)) ∧
  ∀ t : ℝ≥0, TendstoInMeasure P (fun (n : ℕ) ω ↦ ∑ j ∈ Finset.range n,
    let s (i : ℕ) : ℝ≥0 := t * i / n
    σ (X (s j) ω) * (W (s (j + 1)) ω - W (s j) ω)) atTop
    (fun ω ↦ X t ω - x + ζ t ω - ∫ s in (0 : ℝ)..t, b (X s.toNNReal ω))

/-- Admissibility means that the cumulative harvest is adapted and almost surely nonnegative
at zero, nondecreasing, càdlàg and piecewise constant (finite range on each compact time
interval). The controlled SDE has the given positive strong solution, unique up to
indistinguishability, and the expected discounted number of strictly positive jumps,
including one at time zero, is finite.

Sources: Liu and Zervos, arXiv:2403.17875v2, Definition 1 and (8). -/
noncomputable def Admissible (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (b σ r : ℝ → ℝ) (x : ℝ) (ζ X : ℝ≥0 → Ω → ℝ) : Prop :=
  Adapted F ζ ∧ (∀ᵐ ω ∂P, 0 ≤ ζ 0 ω ∧ Monotone (ζ · ω) ∧ IsCadlag (ζ · ω) ∧
    ∀ T, ((ζ · ω) '' Icc 0 T).Finite) ∧ IsStockSolution P F W b σ x ζ X ∧
  (∀ Y, IsStockSolution P F W b σ x ζ Y → ∀ᵐ ω ∂P, ∀ t, Y t ω = X t ω) ∧
  (∫⁻ ω, ∑' t, if preValue 0 ζ t ω < ζ t ω then ENNReal.ofReal (discount r X t ω)
    else 0 ∂P) < ⊤

/-- The band rule requires the jump of the cumulative harvest to be `X(t−) − γ` if
`X(t−) ≥ β`, and zero otherwise, simultaneously at every time almost surely. At time zero
use the pre-initial stock `x`. Valid bands separately require `0 < γ < β` and admissibility.

Sources: Liu and Zervos, arXiv:2403.17875v2, (48). -/
noncomputable def FollowsBand (P : Measure Ω) (x γ β : ℝ) (ζ X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ t, ζ t ω - preValue 0 ζ t ω =
    if β ≤ preValue x X t ω then preValue x X t ω - γ else 0

/-- The expected discounted payoff is the time integral of the running reward plus the sum
over positive impulses of the integral of the marginal revenue over the removed stock, less
one fixed fee per impulse. In both terms use the discount along the *controlled* path.
Positive and negative cash flows are accumulated separately with nonnegative integrals and
sums; expectation is taken after the pathwise net reward. Values are extended real, with
indeterminate infinity minus infinity assigned the lower value by extended-real subtraction.

Sources: Liu and Zervos, arXiv:2403.17875v2, (2)–(3). -/
noncomputable def payoff (P : Measure Ω) (r h k : ℝ → ℝ) (c x : ℝ)
    (ζ X : ℝ≥0 → Ω → ℝ) : EReal :=
  let part (sign : ℝ) (ω : Ω) : ℝ≥0∞ :=
    (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (sign * discount r X s.toNNReal ω * h (X s.toNNReal ω))) +
    ∑' t, if preValue 0 ζ t ω < ζ t ω then
      ENNReal.ofReal (sign * discount r X t ω * ((∫ y in X t ω..preValue x X t ω, k y) - c))
    else 0
  let net (ω : Ω) : EReal := (part 1 ω : EReal) - (part (-1) ω : EReal)
  ((∫⁻ ω, (net ω).toENNReal ∂P) : EReal) - ((∫⁻ ω, (-(net ω)).toENNReal ∂P) : EReal)

/-- The uncontrolled resolvent `R_f(x)` is the expected integral of the discounted running
reward `f` along the uncontrolled process started at `x`. Its probabilistic interpretation
requires finite expected absolute discounted reward; the real integrals are otherwise totalized.

Sources: Liu and Zervos, arXiv:2403.17875v2, (20), (22). -/
noncomputable def resolvent (P : Measure Ω) (U : ℝ → ℝ≥0 → Ω → ℝ) (r f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ω, (∫ s in Ioi (0 : ℝ), discount r (U x) s.toNNReal ω * f (U x s.toNNReal ω)) ∂P

/-- Diffusion and discount data for a fixed harvesting band, with no payoff assumptions.

* The probability measure and filtration satisfy the usual conditions.
* The driving process is standard Brownian motion for this filtration.
* Drift and volatility are locally Lipschitz on the closed half-line.
* Volatility is positive on its interior.
* From each positive start, `U` is the positive nonexplosive uncontrolled strong solution;
  neither endpoint can be reached in finite time. Infinity need not be natural.
* The discount is continuous and bounded on the closed half-line, with positive lower bound.

Sources: Liu and Zervos, arXiv:2403.17875v2, Assumptions 1 and 3, (4), Theorem 5. -/
noncomputable def BandDiffusionData (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
    (W : ℝ≥0 → Ω → ℝ) (U : ℝ → ℝ≥0 → Ω → ℝ) (b σ r : ℝ → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ F.IsRightContinuous ∧ F.IsComplete P ∧ IsBrownianReal W P ∧
  Adapted F W ∧ (∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance)
    (F s) P) ∧ LocallyLipschitzOn (Ici 0) b ∧ LocallyLipschitzOn (Ici 0) σ ∧
  (∀ x > 0, 0 < σ x) ∧ (∀ x > 0, IsStockSolution P F W b σ x 0 (U x)) ∧
  ContinuousOn r (Ici 0) ∧ ∃ l > 0, ∃ u, ∀ x ≥ 0, l ≤ r x ∧ r x ≤ u

/-- The increasing discounted harmonic function is `C²` on positive stocks, has strictly
positive values and derivative there, solves `ℒψ = 0`, and tends to infinity at infinity.
Its positive multiplicative normalization is not fixed.

Sources: Liu and Zervos, arXiv:2403.17875v2, (9)–(12), Theorem 5. -/
noncomputable def IsIncreasingHarmonic (b σ r ψ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 ψ (Ioi 0) ∧ (∀ x > 0, 0 < ψ x ∧ 0 < deriv ψ x ∧ generator b σ r ψ x = 0) ∧
  Tendsto ψ atTop atTop

/-- The data for optimizing over harvesting strategies satisfy the following conditions.

* The usual filtered Brownian space, coefficients, uncontrolled solutions and discount satisfy
  `BandDiffusionData`.
* Infinity is natural: the probability of reaching a fixed positive stock before a fixed
  positive time tends to zero as the initial stock tends to infinity.
* `ψ` is a positive increasing discounted harmonic function as in (9)–(12).
* The running reward is continuous on positive stocks and bounded below there.
* `h/r` has a finite right limit at zero.
* The marginal revenue `k` is absolutely continuous on interior compact intervals.
* `k` is integrable near zero.
* Its primitive `K` is bounded below on positive stocks.
* The expected discounted absolute rewards of `h` and `ℒK` are finite at every positive start.
* `K/ψ` tends to the finite nonnegative value `Kinf` at infinity.
* `Θ` is a continuous representative of `h + ℒK` on positive stocks.
* `Θ/r` strictly increases and then strictly decreases about one interior point.

Sources: Liu and Zervos, arXiv:2403.17875v2, Assumptions 1–4, (9)–(12), (19), (25), (68). -/
noncomputable def HarvestData (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (U : ℝ → ℝ≥0 → Ω → ℝ) (b σ r h k ψ Θ : ℝ → ℝ) (Kinf : ℝ) : Prop :=
  let K (x : ℝ) := ∫ y in (0 : ℝ)..x, k y
  BandDiffusionData P F W U b σ r ∧
  (∀ y > 0, ∀ T : ℝ≥0, 0 < T → Tendsto
    (fun x ↦ P {ω | ∃ t < T, U x t ω = y}) atTop (𝓝 0)) ∧
  IsIncreasingHarmonic b σ r ψ ∧ ContinuousOn h (Ioi 0) ∧ BddBelow (h '' Ioi 0) ∧
  (∃ l : ℝ, Tendsto (fun x ↦ h x / r x) (𝓝[>] 0) (𝓝 l)) ∧
  (∀ a > 0, ∀ d > a, AbsolutelyContinuousOnInterval k a d) ∧ IntervalIntegrable k volume 0 1 ∧
  BddBelow (K '' Ioi 0) ∧ (∀ x > 0, ∀ f ∈ ({h, generator b σ r K} : Set (ℝ → ℝ)),
    (∫⁻ ω, ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal
      (discount r (U x) s.toNNReal ω * |f (U x s.toNNReal ω)|) ∂volume ∂P) < ⊤) ∧
  0 ≤ Kinf ∧ Tendsto (fun x ↦ K x / ψ x) atTop (𝓝 Kinf) ∧ ContinuousOn Θ (Ioi 0) ∧
  (∀ᵐ x ∂volume.restrict (Ioi 0), Θ x = h x + generator b σ r K x) ∧
  ∃ ξ > 0, StrictMonoOn (fun x ↦ Θ x / r x) (Ioo 0 ξ) ∧ StrictAntiOn (fun x ↦ Θ x / r x) (Ioi ξ)

/-- The critical cost is the supremum of `Dβ(γ) − Dβ(β)` over `0 < γ < β` with equal
slope ratios. The supremum in the extended nonnegative reals permits an infinite threshold
and is zero for an empty family. On the strictly decreasing fitted curve in Lemma 6 this
supremum is the negative endpoint limit in (81).

Sources: Liu and Zervos, arXiv:2403.17875v2, Lemma 6, (70)–(81). -/
noncomputable def criticalCost (R ψ : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ (β : ℝ) (γ : ℝ) (_ : 0 < γ ∧ γ < β ∧ slope R ψ γ = slope R ψ β),
    ENNReal.ofReal (surplus R ψ β γ - surplus R ψ β β)

/-- A limiting reset to zero is fitted at cost `c` when `β > 0`, the ratio `q` is below
`q(β)` throughout `(0,β)`, and the right limit of `Dβ(u) − Dβ(β)` at zero is `c`. This
uses a one-sided limit, not the value of a totalized resolvent at zero.

Sources: Liu and Zervos, arXiv:2403.17875v2, Lemma 8, (87)–(88). -/
noncomputable def IsBoundaryBand (R ψ : ℝ → ℝ) (c β : ℝ) : Prop :=
  0 < β ∧ (∀ u ∈ Ioo 0 β, slope R ψ u < slope R ψ β) ∧
    Tendsto (fun u ↦ surplus R ψ β u - surplus R ψ β β) (𝓝[>] 0) (𝓝 c)

end ImpulseHarvesting
