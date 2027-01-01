/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Adjoint

/-!
# Second-order sufficient conditions for chemotactic tumour control

Colli, Signori and Sprekels' second-order sufficient optimality condition for the optimal control
problem of `Domains.Biology.CancerGenomics.ChemotacticTumourControl`, the viscous
Cahn–Hilliard–reaction–diffusion tumour model with chemotaxis: with no final-time tracking
(`b₂ = 0`), an admissible control that satisfies the first-order condition and the coercivity
condition (6.10) on a `τ`-critical cone grows quadratically in `L²(Q)²` over admissible controls
that are close in `L^∞(Q)²`, so it is locally optimal.

The source's statement of Theorem 6.1 does not repeat (6.10) among its hypotheses and prints the
growth estimate for all controls in `L^∞(Q)²`; its proof starts from an arbitrary admissible
control and uses (6.10), so here (6.10) is a hypothesis and the estimate is over `U_ad`.

## References

* P. Colli, A. Signori and J. Sprekels, "Second-order analysis of an optimal control problem in
  a phase field tumor growth model with singular potentials and chemotaxis", arXiv:2009.07574
  (2020; v2 2023), Section 6, (C4), (6.1)–(6.10) and Theorem 6.1. Published version: ESAIM
  Control Optim. Calc. Var. 27 (2021), paper No. 73, <https://doi.org/10.1051/cocv/2021072>.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.PDE.NeumannCylinder

namespace Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model

local notation "Q[" M "]" => volume.restrict (Model.Q M)
variable {M : Model} {c : CostData} {B : ControlBox} {ū u k l : Control}
  {μb φb σb p q r : SpaceTime → ℝ} {δ τ : ℝ}

private theorem size_sq_le (h₁ : MemLp k.1 2 Q[M]) (h₂ : MemLp k.2 2 Q[M]) :
    M.size k ^ 2 ≤ 2 * M.l2NormSq k := by
  unfold size l2NormSq
  rw [integral_add h₁.integrable_sq h₂.integrable_sq]
  refine (show ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) from
    fun a b => by nlinarith [sq_nonneg (a - b)]) _ _ |>.trans_eq ?_
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h₁.aestronglyMeasurable,
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) h₂.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, ← one_div,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]

private theorem projection_bound {a b d s x v L : ℝ} (hs : 0 < s) (hv : a ≤ v ∧ v ≤ b)
    (hx : x = max a (min b (-d / s))) (hsmall : L * |v - x| ≤ τ) :
    L * (v - (if τ < |d + s * x| then x else v)) ^ 2 ≤ (d + s * x) * (v - x) := by
  have hpos : 0 ≤ (d + s * x) * (v - x) := by
    rcases le_total (-d / s) a with ha | ha
    · rw [max_eq_left ((min_le_right _ _).trans ha)] at hx
      rw [hx]
      exact mul_nonneg (by linarith [(div_le_iff₀ hs).mp ha]) (sub_nonneg.mpr hv.1)
    rw [max_eq_right (le_min (hv.1.trans hv.2) ha)] at hx
    rcases le_total b (-d / s) with hb | hb
    · rw [min_eq_left hb] at hx
      rw [hx]
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [(le_div_iff₀ hs).mp hb])
        (sub_nonpos.mpr hv.2)
    rw [min_eq_right hb] at hx
    rw [hx, mul_div_cancel₀ _ hs.ne', add_neg_cancel, zero_mul]
  split_ifs with h
  · rw [← abs_of_nonneg hpos, abs_mul, ← sq_abs, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsmall.trans h.le) (abs_nonneg _)
  simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero] using hpos

private theorem split_direction (hM : M.Assumptions) (hc : c.Assumptions M)
    (hB : B.Assumptions M) (hū : ū ∈ M.admissibleControls B) (hy : M.IsStateSolution ū μb φb σb)
    (ha : M.IsAdjointSolution c ū μb φb σb p q r) (hf : M.SatisfiesFirstOrderCondition c B ū φb p r)
    {L : ℝ} (hL : 0 < L) (hτ : 0 < τ) (hu : u ∈ M.admissibleControls B)
    (hsmall : M.supNorm (u - ū) ≤ ENNReal.ofReal (τ / L)) :
    let k := u - ū
    Integrable (M.marginal c ū φb p r k) Q[M] ∧
    ∃ l ∈ M.criticalCone c B ū φb p r τ, M.size l ≤ M.size k ∧
      M.l2NormSq l + M.l2NormSq (k - l) = M.l2NormSq k ∧
      L * M.l2NormSq (k - l) ≤ ∫ w in M.Q, M.marginal c ū φb p r k w := by
  classical
  intro k
  have : IsFiniteMeasure Q[M] := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  have hh := phase_bounded hM (hM.h_contDiff.continuous.comp_continuousOn hy.2.2.2.1)
  have hd : MemLp (fun w => -M.h (φb w) * p w) 2 Q[M] :=
    hh.neg.mul (ha.2.1.mono_exponent (p := 2) le_top)
  have hr : MemLp r 2 Q[M] := ha.2.2.1.mono_exponent le_top
  have hproj := (satisfiesFirstOrderCondition_iff hM.domain.isBounded hc hB hd hr hū).mp hf
  have h₁ := hd.add ((hū.1.mono_exponent (p := 2) le_top).const_mul c.b₀)
  have h₂ := hr.add ((hū.2.1.mono_exponent (p := 2) le_top).const_mul c.b₀)
  have hk₁ : MemLp k.1 2 Q[M] := (hu.1.sub hū.1).mono_exponent le_top
  have hk₂ : MemLp k.2 2 Q[M] := (hu.2.1.sub hū.2.1).mono_exponent le_top
  have hm : Integrable (M.marginal c ū φb p r k) Q[M] :=
    (h₁.integrable_mul hk₁).add (h₂.integrable_mul hk₂)
  let A := M.activeSet₁ c ū φb p τ
  let D := activeSet₂ c ū r τ
  have hA : NullMeasurableSet A Q[M] := nullMeasurableSet_lt aemeasurable_const h₁.abs.aemeasurable
  have hD : NullMeasurableSet D Q[M] := nullMeasurableSet_lt aemeasurable_const h₂.abs.aemeasurable
  let v : Control := (A.piecewise ū.1 u.1, D.piecewise ū.2 u.2)
  have hv : v ∈ M.admissibleControls B := by
    refine ⟨MemLp.piecewise hA (hū.1.restrict _) (hu.1.restrict _),
      MemLp.piecewise hD (hū.2.1.restrict _) (hu.2.1.restrict _), ?_⟩
    filter_upwards [hu.2.2, hū.2.2] with w hw hw'
    simp only [v, Set.piecewise]
    exact ⟨by split <;> first | exact hw'.1 | exact hw.1,
      by split <;> first | exact hw'.2 | exact hw.2⟩
  let l := v - ū
  have hl : l ∈ M.criticalCone c B ū φb p r τ := sub_mem_criticalCone hv hū (.of_forall fun w =>
    ⟨fun h => by simp only [v, Set.piecewise, ite_eq_left (show w ∈ A from h)],
      fun h => by simp only [v, Set.piecewise, ite_eq_left (show w ∈ D from h)]⟩)
  have hl₁ := hl.1.mono_exponent (p := 2) le_top
  have hl₂ := hl.2.1.mono_exponent (p := 2) le_top
  have hcut (w) : (l.1 w = 0 ∨ l.1 w = k.1 w) ∧ (l.2 w = 0 ∨ l.2 w = k.2 w) := by
    simp only [l, k, v, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Set.piecewise]
    constructor <;> split <;> simp
  have hle {x y : SpaceTime → ℝ} (hx : MemLp x 2 Q[M]) (hy : MemLp y 2 Q[M])
      (hxy : ∀ w, y w = 0 ∨ y w = x w) : lpNorm y 2 Q[M] ≤ lpNorm x 2 Q[M] := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm]
    apply ENNReal.toReal_mono hx.eLpNorm_ne_top
    apply eLpNorm_mono hy.aestronglyMeasurable
    intro w
    rcases hxy w with h | h <;> simp [h]
  have hi : Integrable (fun w => (k - l).1 w ^ 2 + (k - l).2 w ^ 2) Q[M] :=
    (hk₁.sub hl₁).integrable_sq.add (hk₂.sub hl₂).integrable_sq
  refine ⟨hm, l, hl, add_le_add (hle hk₁ hl₁ fun w => (hcut w).1) (hle hk₂ hl₂ fun w => (hcut w).2),
    ?_, ?_⟩
  · unfold l2NormSq
    rw [← integral_add (hl₁.integrable_sq.fun_add hl₂.integrable_sq) hi]
    apply integral_congr_ae
    filter_upwards with w
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
    rcases hcut w with ⟨h | h, h' | h'⟩ <;> rw [h, h'] <;> ring
  · have small (x : SpaceTime → ℝ) (hx : eLpNorm x ⊤ Q[M] ≤ ENNReal.ofReal (τ / L)) :
        ∀ᵐ w ∂Q[M], L * |x w| ≤ τ := by
      have ht : MemLp x ⊤ Q[M] := hx.trans_lt ENNReal.ofReal_lt_top
      have hb : lpNorm x ⊤ Q[M] ≤ τ / L := by
        rw [← toReal_eLpNorm, ← ENNReal.toReal_ofReal (div_nonneg hτ.le hL.le)]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
      filter_upwards [ae_le_lpNorm_exponent_top ht] with w hw
      rw [Real.norm_eq_abs] at hw
      exact (le_div_iff₀' hL).mp (hw.trans hb)
    unfold l2NormSq
    rw [← integral_const_mul]
    apply integral_mono_ae (hi.const_mul L) hm
    obtain ⟨hs, ht⟩ := max_le_iff.mp hsmall
    filter_upwards [hu.2.2, hproj.1, hproj.2, small k.1 hs, small k.2 ht] with w hw ha hb hs ht
    have ha' : ū.1 w = max (B.lower.1 w) (min (B.upper.1 w) (-(-M.h (φb w) * p w) / c.b₀)) :=
      by simpa only [neg_mul, neg_neg] using ha
    have h := projection_bound hc.b₀_pos hw.1 ha' hs
    have h' := projection_bound hc.b₀_pos hw.2 hb ht
    rw [mul_add]
    simp only [marginal, k, l, v, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply,
      sub_sub_sub_cancel_right, Set.piecewise, A, D, activeSet₁, activeSet₂, Set.mem_ofPred_eq]
    exact add_le_add h h'

private theorem absorb_error {C b N m S R H I J J₀ : ℝ} (hδ : 0 < δ) (hb : 0 < b)
    (hN : N ^ 2 ≤ 2 * (S + R)) (hm : m ^ 2 ≤ 2 * R) (hsmall : C * N ≤ δ / 16)
    (hI : (δ / 2 + 8 * C ^ 2 / δ) * R ≤ I) (hH : δ * S ≤ H)
    (hJ : J₀ + I + H / 2 + b / 2 * (S + R - S) ≤ J + C * N * (N ^ 2 + m)) :
    J₀ + δ / 4 * (S + R) ≤ J := by
  have hR : 0 ≤ R := by linarith only [hm, sq_nonneg m]
  have hcross : C * N * m ≤ δ / 16 * N ^ 2 + 8 * C ^ 2 / δ * R := by
    apply le_of_mul_le_mul_left _ hδ
    rw [mul_add δ, ← mul_assoc δ (8 * _ / _), mul_div_cancel₀ _ hδ.ne']
    linarith only [sq_nonneg (δ * N - 8 * C * m), mul_le_mul_of_nonneg_left hm (sq_nonneg C)]
  linarith only [hJ, hH, hI, hcross, mul_nonneg hb.le hR,
    mul_le_mul_of_nonneg_right hsmall (sq_nonneg N), mul_le_mul_of_nonneg_left hN hδ.le]

end Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model

namespace WantedExt.Biology.CancerGenomics.ChemotacticTumourSecondOrderWanted

open Domains.Biology.CancerGenomics.ChemotacticTumourControl

/-- **Second-order sufficient optimality condition for chemotactic tumour control.** Assume
`Model.Assumptions` ((W1)–(W4), (S1)–(S4), (2.33)–(2.34) on a smooth bounded domain
`Ω ⊂ ℝ³`), (C1)–(C3) and (C4) `b₂ = 0`. Let `ū ∈ U_ad` have strong solution `(μ̄, φ̄, σ̄)` and
adjoint state `(p, q, r)`, satisfy the first-order condition
`∫_Q (d + b₀ ū) · (u - ū) ≥ 0` for all `u ∈ U_ad`, with `d = (-𝕙(φ̄) p, r)`,
and satisfy the coercivity condition (6.10): for some `δ, τ > 0`,
`D²J_red(ū)[k, k] ≥ δ ‖k‖²_{L²(Q)²}` for every `k` in the `τ`-critical cone `C_τ(ū)`
(`Model.IsSecondOrderCoercive`, with `D²J_red(ū)[k, k]` given by `Model.secondVariation`). Then
there are `ε₁, ε₂ > 0` such that `J(φ, u) ≥ J(φ̄, ū) + ε₁ ‖u - ū‖²_{L²(Q)²}` for every
`u ∈ U_ad` with `‖u - ū‖_{L^∞(Q)²} ≤ ε₂` and every strong solution `(μ, φ, σ)` for `u`. In
particular `ū` is a local minimizer of the reduced cost on `U_ad` in the `L^∞(Q)²` topology.

Source: P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Section 6, (C4), (6.7)–(6.10)
and Theorem 6.1. -/
public theorem secondOrder_sufficient (M : Model) (hM : M.Assumptions) (c : CostData)
    (hc : c.Assumptions M) (hb₂ : c.b₂ = 0) (B : ControlBox) (hB : B.Assumptions M)
    (ū : Control) (hū : ū ∈ M.admissibleControls B) (μb φb σb : SpaceTime → ℝ)
    (hy : M.IsStateSolution ū μb φb σb) (p q r : SpaceTime → ℝ)
    (hadj : M.IsAdjointSolution c ū μb φb σb p q r)
    (hfoc : M.SatisfiesFirstOrderCondition c B ū φb p r) (δ τ : ℝ) (hδ : 0 < δ) (hτ : 0 < τ)
    (hcoer : M.IsSecondOrderCoercive c B ū μb φb σb p q r δ τ) :
    ∃ ε₁ ε₂ : ℝ, 0 < ε₁ ∧ 0 < ε₂ ∧ ∀ u ∈ M.admissibleControls B,
      M.supNorm (u - ū) ≤ ENNReal.ofReal ε₂ → ∀ μ φ σ : SpaceTime → ℝ,
        M.IsStateSolution u μ φ σ → M.cost c φb ū + ε₁ * M.l2NormSq (u - ū) ≤ M.cost c φ u := by
  obtain ⟨C, ε, hC, hε, hcompare⟩ := Model.compare_cost hM hc hb₂ hy hū.1 hū.2.1 hadj
  obtain ⟨D, hD, hsize⟩ := Model.size_bound hM
  let L := δ / 2 + 8 * C ^ 2 / δ
  have hL : 0 < L := by unfold L; positivity
  let ρ := min ε (min (τ / L) (δ / 16 / (C * D)))
  have hρ : 0 < ρ := by unfold ρ; positivity
  refine ⟨δ / 4, ρ, by positivity, hρ, ?_⟩
  intro u hu hsmall μ φ σ hs
  let k := u - ū
  have hr : ρ ≤ ε := min_le_left _ _
  have ht : ρ ≤ τ / L := (min_le_right _ _).trans (min_le_left _ _)
  have hd : ρ ≤ δ / 16 / (C * D) := (min_le_right _ _).trans (min_le_right _ _)
  have hn : C * M.size k ≤ δ / 16 := by
    refine (mul_le_mul_of_nonneg_left (hsize k ρ hρ hsmall) (zero_le_one.trans hC)).trans ?_
    rw [← mul_assoc]
    exact (le_div_iff₀' (by positivity : 0 < C * D)).mp hd
  obtain ⟨hm, l, hl, hle, he, hi⟩ := Model.split_direction hM hc hB hū hy hadj hfoc hL hτ hu
    (hsmall.trans (ENNReal.ofReal_le_ofReal ht))
  have : IsFiniteMeasure (volume.restrict M.Q) := isFiniteMeasure_restrict.mpr
    (volume_cylinder_lt_top hM.domain.isBounded M.T).ne
  have hk₁ : MemLp k.1 2 (volume.restrict M.Q) := (hu.1.sub hū.1).mono_exponent le_top
  have hk₂ : MemLp k.2 2 (volume.restrict M.Q) := (hu.2.1.sub hū.2.1).mono_exponent le_top
  have hl₁ := hl.1.mono_exponent (p := 2) le_top
  have hl₂ := hl.2.1.mono_exponent (p := 2) le_top
  obtain ⟨η, ξ, θ, hlin, hcost⟩ := hcompare u l μ φ σ hs hk₁ hk₂
    (hsmall.trans (ENNReal.ofReal_le_ofReal hr)) hl₁ hl₂ hle hm
  have hk := Model.size_sq_le (M := M) (k := k) hk₁ hk₂
  have hkl := Model.size_sq_le (M := M) (k := k - l) (hk₁.sub hl₁) (hk₂.sub hl₂)
  change M.l2NormSq l + M.l2NormSq (k - l) = M.l2NormSq k at he
  rw [← he] at hk hcost ⊢
  exact Model.absorb_error hδ hc.b₀_pos hk hkl hn hi (hcoer l hl η ξ θ hlin) hcost

end WantedExt.Biology.CancerGenomics.ChemotacticTumourSecondOrderWanted
