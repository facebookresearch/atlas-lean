/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DarcyPermeabilityLimit.TimeCompactness
import Domains.Biology.CancerGenomics.CahnHilliardEarlyStates
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity

/-!
# Weak limits of the nonlinear terms

To pass products, approximate an arbitrary square-integrable test by a bounded simple
function, uniformly in the weakly convergent factor. The other factor may then converge in
square mean. For pointwise limits use uniform integrability on the finite cylinder.
-/

open Domains.Biology.CancerGenomics.CahnHilliardDarcyChemotaxis
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E mixedDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MeasureTheory Filter Topology Set
open scoped ENNReal ContDiff

namespace Domains.Biology.CancerGenomics.DarcyPermeabilityLimit

local notation "X" => E 3
local notation "Field3" => ℝ → X → ℝ
local notation "Z" => ℝ × X

variable {μ : Measure ℝ} {ν : Measure X} {w v : ℕ → Field3} {u z : Field3} {C : ℝ≥0∞}

local notation "Q" => μ.prod ν

private theorem integral_error {a b c : Z → ℝ} (ha : MemLp a 2 Q)
    (hb : MemLp b 2 Q) (hc : MemLp c 2 Q) :
    edist (∫ y, a y * b y ∂Q) (∫ y, a y * c y ∂Q) ≤ eLpNorm a 2 Q * eLpNorm (b - c) 2 Q := by
  rw [eDist_eq_eNorm_sub, ← integral_sub (f := fun y => a y * b y) (g := fun y => a y * c y)
    (ha.integrable_mul hb) (ha.integrable_mul hc)]
  simp only [← mul_sub]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_eNorm_le_eLpNorm_one.trans ?_)
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (φ := a) (f := b - c) zero_lt_one

/-- When the sequence is uniformly bounded in `L²` on the product and the limit belongs to
`L²`, convergence against bounded tests extends to every `L²` test. -/
public theorem FieldLimit.pair_two (h : FieldLimit μ ν w u) (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ C)
    (hu : MemLp (Function.uncurry u) 2 Q) {ψ : Z → ℝ} (hψ : MemLp ψ 2 Q) :
    Tendsto (fun n => ∫ y, w n y.1 y.2 * ψ y ∂Q) atTop (𝓝 (∫ y, u y.1 y.2 * ψ y ∂Q)) := by
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  let D := eLpNorm (Function.uncurry u) 2 Q
  have ht : Tendsto (fun δ : ℝ≥0∞ => δ) (𝓝 0) (𝓝 0) := tendsto_id
  have hd := ((ENNReal.Tendsto.const_mul ht (.inr hC)).add ht).add
    (ENNReal.Tendsto.const_mul ht (.inr hu.eLpNorm_ne_top))
  rw [mul_zero, zero_add, mul_zero, zero_add] at hd
  obtain ⟨δ, hδ, hsmall⟩ := ENNReal.nhds_zero_basis_Iic.mem_iff.mp
    (hd.eventually (gt_mem_nhds hε))
  obtain ⟨b, hdis, hm⟩ := hψ.exists_simpleFunc_eLpNorm_sub_lt (by simp) hδ.ne'
  have htarget : C * δ + δ + D * δ < ε := hsmall (mem_Iic.mpr le_rfl)
  filter_upwards [EMetric.tendsto_nhds.mp (h.pair b (b.memLp_top Q)) δ hδ] with n hn
  have hw : MemLp (Function.uncurry (w n)) 2 Q := (hb n).trans_lt (lt_top_iff_ne_top.mpr hC)
  refine (edist_triangle4 _ (∫ y, w n y.1 y.2 * b y ∂Q) (∫ y, u y.1 y.2 * b y ∂Q) _).trans_lt
    (lt_of_le_of_lt (add_le_add (add_le_add ?_ hn.le) ?_) htarget)
  · exact (integral_error hw hψ hm).trans (mul_le_mul' (hb n) hdis.le)
  · rw [edist_comm]
    exact (integral_error hu hψ hm).trans (mul_le_mul_right hdis.le _)

/-- Multiply a sequence converging against bounded tests by jointly almost everywhere
measurable, square-integrable fields converging in `L²` to a jointly measurable `L²` field.
If the first sequence is uniformly bounded in `L²` and its limit is in `L²`, the products
converge against every bounded test. -/
public theorem FieldLimit.mul_strong (h : FieldLimit μ ν w u) (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ C)
    (hu : MemLp (Function.uncurry u) 2 Q) (hv : ∀ n, MemLp (Function.uncurry (v n)) 2 Q)
    (hz : MemLp (Function.uncurry z) 2 Q) (hm : Measurable (Function.uncurry z))
    (ht : Tendsto (fun n => eLpNorm (Function.uncurry (v n) - Function.uncurry z) 2 Q)
      atTop (𝓝 0)) : FieldLimit μ ν (fun n => w n * v n) (u * z) := by
  have hw (n) : MemLp (Function.uncurry (w n)) 2 Q := (hb n).trans_lt (lt_top_iff_ne_top.mpr hC)
  refine ⟨h.measurable.mul hm, fun n => (hw n).mul (hv n), hu.mul hz, fun ψ hψ => ?_⟩
  have hvψ (n) : MemLp (Function.uncurry (v n) * ψ) 2 Q := (hv n).mul hψ
  have hzψ : MemLp (Function.uncurry z * ψ) 2 Q := hz.mul hψ
  have hp := h.pair_two hC hb hu hzψ
  have he := ENNReal.Tendsto.const_mul
    (ENNReal.Tendsto.mul_const ht (Or.inr hψ.eLpNorm_ne_top)) (Or.inr hC)
  rw [zero_mul, mul_zero] at he
  let L := ∫ y, u y.1 y.2 * (z y.1 y.2 * ψ y) ∂Q
  let I := fun n => ∫ y, w n y.1 y.2 * (z y.1 y.2 * ψ y) ∂Q
  have hi : Tendsto (fun n => edist (I n) L) atTop (𝓝 0) := by
    rw [← edist_self L]
    exact hp.edist tendsto_const_nhds
  have H := he.add hi
  rw [add_zero] at H
  simp only [Pi.mul_apply, mul_assoc]
  refine EMetric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [H.eventually (gt_mem_nhds hε)] with n hn
  refine (edist_triangle _ (I n) L).trans_lt (lt_of_le_of_lt (add_le_add ?_ le_rfl) hn)
  refine (integral_error (hw n) (hvψ n) hzψ).trans (mul_le_mul' (hb n) ?_)
  rw [← sub_mul]
  exact eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos (φ := Function.uncurry (v n) -
    Function.uncurry z) (f := ψ) 2 (by norm_num)

/-! ### Linear combinations and coefficients -/

/-- The pointwise sum of two sequences converging against bounded tests converges to the
sum of their limits. -/
public theorem FieldLimit.add (h : FieldLimit μ ν w u) (h' : FieldLimit μ ν v z) :
    FieldLimit μ ν (fun n => w n + v n) (u + z) := by
  refine ⟨h.measurable.add h'.measurable, fun n => (h.terms n).add (h'.terms n),
    h.limit.add h'.limit, fun ψ hψ => ?_⟩
  have he {a b : Field3} (ha : MemLp (Function.uncurry a) 1 Q)
      (hb : MemLp (Function.uncurry b) 1 Q) :
      (∫ y, (a + b) y.1 y.2 * ψ y ∂Q) =
        (∫ y, a y.1 y.2 * ψ y ∂Q) + ∫ y, b y.1 y.2 * ψ y ∂Q := by
    simp only [Pi.add_apply, add_mul]
    exact integral_add (ha.integrable_mul hψ) (hb.integrable_mul hψ)
  rw [he h.limit h'.limit]
  exact ((h.pair ψ hψ).add (h'.pair ψ hψ)).congr'
    (Eventually.of_forall fun n => (he (h.terms n) (h'.terms n)).symm)

/-- Multiplication of every field and its limit by the same real constant preserves
convergence against bounded tests. -/
public theorem FieldLimit.scale (h : FieldLimit μ ν w u) (a : ℝ) :
    FieldLimit μ ν (fun n t x => a * w n t x) (fun t x => a * u t x) := by
  refine ⟨measurable_const.mul h.measurable, fun n => (h.terms n).const_mul a,
    h.limit.const_mul a, fun ψ hψ => ?_⟩
  simp only [mul_assoc, integral_const_mul]
  exact (h.pair ψ hψ).const_mul a

/-- Subtraction of two sequences converging against bounded tests gives convergence to the
difference of the limits. -/
public theorem FieldLimit.sub (h : FieldLimit μ ν w u) (h' : FieldLimit μ ν v z) :
    FieldLimit μ ν (fun n => w n - v n) (u - z) := by
  have he (a b : Field3) : a - b = a + (fun t x => -1 * b t x) := by
    ext t x
    simp [sub_eq_add_neg]
  simp_rw [he]
  exact h.add (h'.scale (-1))

/-- Multiplying the fields and their limit by the same bounded measurable function of
space and time preserves convergence against bounded tests. -/
public theorem FieldLimit.mul_fixed (h : FieldLimit μ ν w u) {a : Field3}
    (ha : Measurable (Function.uncurry a)) (hb : MemLp (Function.uncurry a) ⊤ Q) :
    FieldLimit μ ν (fun n => w n * a) (u * a) := by
  refine ⟨h.measurable.mul ha, fun n => (h.terms n).mul hb, h.limit.mul hb, fun ψ hψ => ?_⟩
  simp only [Pi.mul_apply, mul_assoc]
  exact h.pair (Function.uncurry a * ψ) (hb.mul hψ)

/-- A finite sum of families converging against bounded tests converges against bounded
tests to the sum of their limits. -/
public theorem FieldLimit.sum {ι : Type} (s : Finset ι) {f : ι → ℕ → Field3} {g : ι → Field3}
    (h : ∀ i ∈ s, FieldLimit μ ν (f i) (g i)) :
    FieldLimit μ ν (fun n => ∑ i ∈ s, f i n) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨measurable_zero, fun _ => MemLp.zero, MemLp.zero, fun ψ _ => ?_⟩
    exact tendsto_const_nhds
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- `L¹` convergence on a product of measures implies convergence against bounded tests,
provided each term is integrable and the integrable limit is jointly measurable. -/
public theorem fieldLimit_of_L1 (hw : ∀ n, MemLp (Function.uncurry (w n)) 1 Q)
    (hu : MemLp (Function.uncurry u) 1 Q) (hm : Measurable (Function.uncurry u))
    (ht : Tendsto (fun n => eLpNorm (Function.uncurry (w n) - Function.uncurry u) 1 Q)
      atTop (𝓝 0)) : FieldLimit μ ν w u := by
  refine ⟨hm, hw, hu, fun ψ hψ => ?_⟩
  refine tendsto_integral_of_L1' (Function.uncurry u * ψ)
    (F := fun n => Function.uncurry (w n) * ψ)
    (Eventually.of_forall fun n => (hw n).integrable_mul hψ) ?_
  have hl := ENNReal.Tendsto.mul_const ht (.inr hψ.eLpNorm_ne_top)
  rw [zero_mul] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl (fun _ => zero_le) ?_
  intro n
  dsimp only
  rw [← sub_mul]
  exact eLpNorm_smul_le_eLpNorm_mul_eLpNorm_top_of_pos (φ := Function.uncurry (w n) -
    Function.uncurry u) (f := ψ) 1 zero_lt_one

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- On a product of finite measures, almost everywhere convergence of real fields to a
jointly measurable field, with a common finite cylinder `L²` bound, implies convergence
against bounded tests. -/
public theorem fieldLimit_of_ae (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ C) (hm : Measurable (Function.uncurry u))
    (ht : ∀ᵐ y ∂Q, Tendsto (fun n => w n y.1 y.2) atTop (𝓝 (u y.1 y.2))) :
    FieldLimit μ ν w u := by
  obtain ⟨hui, -⟩ := extract_scalar (w := fun n => Function.uncurry (w n))
    (by norm_num : (1 : ℝ≥0∞) < 2) (by simp) hC hb
  have hu : MemLp (Function.uncurry u) 1 Q := hui.memLp_of_ae_tendsto ht
  exact fieldLimit_of_L1 hui.memLp hu hm (tendsto_Lp_finite_of_tendsto_ae le_rfl
    (by simp) hui.aestronglyMeasurable hu hui.unifIntegrable ht)

/-- On a product of finite measures, multiply a sequence converging against bounded tests
by a uniformly bounded sequence of jointly almost everywhere strongly measurable coefficients
converging almost everywhere to a jointly measurable coefficient. If the original fields are
uniformly bounded in `L²` and their limit is in `L²`, the products converge against bounded
tests to the product of the limits. -/
public theorem FieldLimit.mul_coefficient (h : FieldLimit μ ν w u) (hC : C ≠ ⊤)
    (hb : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ C) (hu : MemLp (Function.uncurry u) 2 Q)
    (hv : ∀ n, AEStronglyMeasurable (Function.uncurry (v n)) Q)
    (hm : Measurable (Function.uncurry z)) {K : ℝ} (hk : ∀ n t x, |v n t x| ≤ K)
    (ht : ∀ᵐ y ∂Q, Tendsto (fun n => v n y.1 y.2) atTop (𝓝 (z y.1 y.2))) :
    FieldLimit μ ν (fun n => w n * v n) (u * z) := by
  have hnorm (n) : ∀ᵐ y ∂Q, ‖Function.uncurry (v n) y‖ ≤ K :=
    Eventually.of_forall fun y => hk n y.1 y.2
  have hz : MemLp (Function.uncurry z) 2 Q := by
    apply MemLp.of_bound hm.aestronglyMeasurable K
    filter_upwards [ht] with y hy
    exact le_of_tendsto hy.norm (Eventually.of_forall fun n => hk n y.1 y.2)
  have hvi (n) : MemLp (Function.uncurry (v n)) 2 Q := MemLp.of_bound (hv n) K (hnorm n)
  refine h.mul_strong hC hb hu hvi hz hm
    (tendsto_Lp_finite_of_tendsto_ae (by norm_num) (by simp) hv hz ?_ ht)
  refine (unifIntegrable_const (by norm_num) (by simp) (memLp_const K)).ae_mono hv ?_
  intro n
  filter_upwards with y
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((hk n y.1 y.2).trans (le_abs_self K))

/-! ### Sources of linear growth -/

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private theorem linear_bound {L : ℝ → ℝ → ℝ} (hL : Continuous (Function.uncurry L))
    {K : ℝ} (hg : ∀ a b, |L a b| ≤ K * (1 + |a| + |b|))
    (hu : AEStronglyMeasurable (Function.uncurry u) Q)
    (hz : AEStronglyMeasurable (Function.uncurry z) Q)
    (ha : eLpNorm (Function.uncurry u) 2 Q ≤ C) (hb : eLpNorm (Function.uncurry z) 2 Q ≤ C) :
    eLpNorm (Function.uncurry fun t x => L (u t x) (z t x)) 2 Q ≤
      ENNReal.ofReal K * (eLpNorm (fun _ : Z => (1 : ℝ)) 2 Q + C + C) := by
  let a := fun y => ‖Function.uncurry u y‖
  let b := fun y => ‖Function.uncurry z y‖
  let f := fun _ : Z => (1 : ℝ)
  have hm := (hL.measurable.comp_aemeasurable
    (hu.aemeasurable.prodMk hz.aemeasurable)).aestronglyMeasurable
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := f + a + b) (c := K) hm ?_ 2).trans ?_
  · filter_upwards with y
    have hnn : 0 ≤ (f + a + b) y := by simp only [Pi.add_apply, f, a, b]; positivity
    rw [Real.norm_of_nonneg hnn]
    exact hg _ _
  · have ha' : eLpNorm a 2 Q ≤ C := (eLpNorm_norm _ hu).le.trans ha
    have hb' : eLpNorm b 2 Q ≤ C := (eLpNorm_norm _ hz).le.trans hb
    exact mul_le_mul_right ((eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (add_le_add ((eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
        (add_le_add le_rfl ha')) hb')) _

/-- On a product of finite measures let three sequences converge against all bounded tests,
with a uniform `L²` bound on each, and the third limit in `L²`. Assume the first two sequences
also converge almost everywhere. For a continuous function `L` of at most linear growth and a
bounded continuous function `H`, the sources `L(w,v) - H(w,v) * b` then converge against all
bounded tests to the source evaluated at the three limits. -/
public theorem source_limit {b : ℕ → Field3} {y : Field3} (hw : FieldLimit μ ν w u)
    (hv : FieldLimit μ ν v z) (hb : FieldLimit μ ν b y) (hC : C ≠ ⊤)
    (hw' : ∀ n, eLpNorm (Function.uncurry (w n)) 2 Q ≤ C)
    (hv' : ∀ n, eLpNorm (Function.uncurry (v n)) 2 Q ≤ C)
    (hb' : ∀ n, eLpNorm (Function.uncurry (b n)) 2 Q ≤ C) (hy : MemLp (Function.uncurry y) 2 Q)
    (ht : ∀ᵐ p ∂Q, Tendsto (fun n => w n p.1 p.2) atTop (𝓝 (u p.1 p.2)) ∧
      Tendsto (fun n => v n p.1 p.2) atTop (𝓝 (z p.1 p.2)))
    {L H : ℝ → ℝ → ℝ} (hL : Continuous (Function.uncurry L)) (hH : Continuous (Function.uncurry H))
    {K : ℝ} (hg : ∀ a b, |L a b| ≤ K * (1 + |a| + |b|)) (hk : ∀ a b, |H a b| ≤ K) :
    FieldLimit μ ν (fun n t x => L (w n t x) (v n t x) - H (w n t x) (v n t x) * b n t x)
      (fun t x => L (u t x) (z t x) - H (u t x) (z t x) * y t x) := by
  have hm := hw.measurable.prodMk hv.measurable
  have h₁ : FieldLimit μ ν (fun n t x => L (w n t x) (v n t x))
      (fun t x => L (u t x) (z t x)) := by
    refine fieldLimit_of_ae (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨(memLp_const (μ := Q) (p := 2) (1 : ℝ)).eLpNorm_ne_top, hC⟩, hC⟩))
      (fun n => linear_bound hL hg (hw.terms n).aestronglyMeasurable
        (hv.terms n).aestronglyMeasurable (hw' n) (hv' n)) (hL.measurable.comp hm) ?_
    exact ht.mono fun _ h => (hL.tendsto _).comp (h.1.prodMk_nhds h.2)
  have h₂ := hb.mul_coefficient (v := fun n t x => H (w n t x) (v n t x))
    (z := fun t x => H (u t x) (z t x)) hC hb' hy
    (fun n => (hH.measurable.comp_aemeasurable
      ((hw.terms n).aemeasurable.prodMk (hv.terms n).aemeasurable)).aestronglyMeasurable)
    (hH.measurable.comp hm) (fun _ _ _ => hk _ _)
    (ht.mono fun _ h => (hH.tendsto _).comp (h.1.prodMk_nhds h.2))
  simp_rw [mul_comm (H _ _)]
  exact h₁.sub h₂

/-! ### The chemical potential -/

open Domains.Biology.CancerGenomics.CahnHilliardEarlyStates (mixedDeriv_single)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)

local notation "Idx" => Fin 3 → ℕ
variable {Ω : Set X} {T : ℝ}
local notation "τ" => volume.restrict (Ioo 0 T)
local notation "σ" => volume.restrict Ω

/-- A continuous composition of an `H²` field on a bounded three-dimensional `C³` domain
is essentially bounded there. -/
public theorem bounded_composition (hΩ : IsBoundedC3Domain Ω) {a : X → ℝ}
    {D : Idx → X → ℝ} (h : IsSobolevWitness 2 2 Ω a D) {V : ℝ → ℝ} (hV : Continuous V) :
    MemLp (fun x => V (a x)) ⊤ σ := by
  obtain ⟨C, hC, hb⟩ := h2_sup_bound hΩ
  have ha : MemLp a ⊤ σ := (hb _ _ h).trans_lt (lt_top_iff_ne_top.mpr
    (ENNReal.mul_ne_top hC.ne (ENNReal.sum_ne_top.mpr fun m hm =>
      (h.2 m (Finset.mem_filter.mp hm).2).1.eLpNorm_ne_top)))
  obtain ⟨M, hM⟩ := IsCompact.exists_bound_of_continuousOn
    (isCompact_closedBall (0 : ℝ) (eLpNorm a ⊤ σ).toReal) hV.continuousOn
  refine memLp_top_of_bound (hV.comp_aestronglyMeasurable ha.aestronglyMeasurable) M ?_
  filter_upwards [ae_le_eLpNormEssSup (f := a) (μ := σ)] with x hx
  apply hM
  rw [Metric.mem_closedBall, dist_zero_right, ← toReal_eNorm]
  exact ENNReal.toReal_mono ha.eLpNorm_ne_top (hx.trans eLpNormEssSup_le_eLpNorm_top)

private theorem chemical_interior (hΩ : IsBoundedC3Domain Ω) {a b d : X → ℝ}
    {D : Idx → X → ℝ} (ha : IsSobolevWitness 2 2 Ω a D) (hb : MemLp b 2 σ) (hd : MemLp d 2 σ)
    {V : ℝ → ℝ} (hV : Continuous V) (B χ : ℝ)
    (he : ∀ (ζ : X → ℝ) (P : Idx → X → ℝ), IsSobolevWitness 1 2 Ω ζ P →
      (∫ x in Ω, b x * ζ x) = ∫ x in Ω, (V (a x) * ζ x +
        B * (∑ i, D (Pi.single i 1) x * P (Pi.single i 1) x) - χ * d x * ζ x)) :
    (fun x => V (a x)) =ᵐ[σ] fun x => b x + χ * d x +
      B * ∑ i, D (Pi.single i 1 + Pi.single i 1) x := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let m := fun i : Fin 3 => (Pi.single i 1 : Idx)
  let P := fun i => D (m i + m i)
  have hP (i) : MemLp (P i) 2 σ := (ha.2 _ (by simp [m, Finset.sum_add_distrib])).1
  have hsum := memLp_finsetSum Finset.univ (fun i _ => hP i)
  have hva : MemLp (fun x => V (a x)) 2 σ := (bounded_composition hΩ ha hV).mono_exponent le_top
  refine ae_eq_of_test hΩ.2.2.1 hva ((hb.add (hd.const_mul χ)).add (hsum.const_mul B)) ?_
  intro ζ hζ
  have hz := smooth_witness Ω 2 hζ.1 hζ.2.1
  let R := fun i x => D (m i) x * mixedDeriv (m i) ζ x
  let S := fun i x => P i x * ζ x
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (R i) σ :=
    (ha.2 (m i) (by simp [m])).1.integrable_mul (hz.2 (m i) (by simp [m])).1
  have hj (i) (_ : i ∈ Finset.univ) : Integrable (S i) σ := (hP i).integrable_mul hz.1
  have hparts (i) : (∫ x in Ω, R i x) = -∫ x in Ω, S i x := by
    have h := ((partial_witness ha i).2 (m i) (by simp [m])).2.2.2 ζ hζ
    simpa [R, S, P, m] using h
  have e := he _ _ hz
  change (∫ x in Ω, b x * ζ x) = ∫ x in Ω,
    (V (a x) * ζ x + B * (∑ i, R i x) - χ * d x * ζ x) at e
  have hbζ : Integrable (fun x => b x * ζ x) σ := hb.integrable_mul hz.1
  have hdζ : Integrable (fun x => d x * ζ x) σ := hd.integrable_mul hz.1
  have hvζ : Integrable (fun x => V (a x) * ζ x) σ := hva.integrable_mul hz.1
  have hr : Integrable (fun x => B * (∑ i, R i x)) σ := (integrable_finsetSum _ hi).const_mul B
  have hr' : Integrable (fun x => B * (∑ i, S i x)) σ := (integrable_finsetSum _ hj).const_mul B
  simp only [mul_assoc χ] at e
  rw [integral_sub (f := fun x => V (a x) * ζ x + B * (∑ i, R i x)) (hvζ.add hr)
    (hdζ.const_mul χ), integral_add hvζ hr, integral_const_mul, integral_const_mul,
    integral_finsetSum _ hi] at e
  simp_rw [hparts, Finset.sum_neg_distrib] at e
  change (∫ x in Ω, V (a x) * ζ x) = ∫ x in Ω, (b x + χ * d x + B * (∑ i, P i x)) * ζ x
  simp only [add_mul, mul_assoc, Finset.sum_mul]
  rw [integral_add (f := fun x => b x * ζ x + χ * (d x * ζ x))
    (g := fun x => B * (∑ i, S i x)) (hbζ.add (hdζ.const_mul χ)) hr',
    integral_add hbζ (hdζ.const_mul χ), integral_const_mul, integral_const_mul,
    integral_finsetSum _ hj]
  linarith

private theorem potential_bound {a b d : Field3} {D : Idx → Field3}
    (hΩ : IsBoundedC3Domain Ω) (ha : IsBochnerSobolev 3 2 2 Ω T a D)
    (hD : bochnerSobolevNorm 3 2 2 Ω T D ≤ C)
    (hb : eLpNorm (Function.uncurry b) 2 (Measure.prod τ σ) ≤ C)
    (hd : eLpNorm (Function.uncurry d) 2 (Measure.prod τ σ) ≤ C)
    (hC : C ≠ ⊤) {V : ℝ → ℝ} (hV : Continuous V) (B χ : ℝ)
    (he : ∀ᵐ t ∂τ, ∀ (ζ : X → ℝ) (P : Idx → X → ℝ), IsSobolevWitness 1 2 Ω ζ P →
      (∫ x in Ω, b t x * ζ x) = ∫ x in Ω, (V (a t x) * ζ x +
        B * (∑ i, D (Pi.single i 1) t x * P (Pi.single i 1) x) - χ * d t x * ζ x)) :
    eLpNorm (Function.uncurry fun t x => V (a t x)) 2 (Measure.prod τ σ) ≤
      C + ‖χ‖ₑ * C + ‖B‖ₑ * ∑ _ : Fin 3, C := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  let ρ := Measure.prod τ σ
  let P := fun i : Fin 3 => Function.uncurry (D (Pi.single i 1 + Pi.single i 1))
  let R := Function.uncurry b + χ • Function.uncurry d + B • (∑ i, P i)
  have hp (i) : eLpNorm (P i) 2 ρ ≤ C := by
    refine ((cylinder_bound hΩ ha).2 _ ?_).trans hD
    simp [Finset.sum_add_distrib]
  have hlt := lt_top_iff_ne_top.mpr hC
  have hbm : MemLp (Function.uncurry b) 2 ρ := hb.trans_lt hlt
  have hdm : MemLp (Function.uncurry d) 2 ρ := hd.trans_lt hlt
  have hpm (i) : MemLp (P i) 2 ρ := (hp i).trans_lt hlt
  have hr : MemLp R 2 ρ := (hbm.add (hdm.const_smul χ)).add
    ((memLp_finsetSum' _ fun i _ => hpm i).const_smul B)
  have hm := ha.1
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm
  have heq : ∀ᵐ t ∂τ, (fun x => V (a t x)) =ᵐ[σ] fun x => R (t, x) := by
    filter_upwards [ha.2.2.1, he, hbm.aestronglyMeasurable.prodMk_left,
      hdm.aestronglyMeasurable.prodMk_left, hbm.integrable_sq.prod_right_ae,
      hdm.integrable_sq.prod_right_ae] with t ht htest hb' hd' hb'' hd''
    have h₁ : MemLp (b t) 2 σ := (memLp_two_iff_integrable_sq hb').mpr hb''
    have h₂ : MemLp (d t) 2 σ := (memLp_two_iff_integrable_sq hd').mpr hd''
    have ha' : IsSobolevWitness 2 2 Ω (a t) (fun m => D m t) :=
      ⟨ht.1, fun m h => ht.2 m (h.trans (by decide))⟩
    simpa only [R, P, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      Function.uncurry_apply_pair] using chemical_interior hΩ ha' h₁ h₂ hV B χ htest
  have he' : eLpNorm (Function.uncurry fun t x => V (a t x)) 2 ρ = eLpNorm R 2 ρ := by
    have hV' : AEStronglyMeasurable (Function.uncurry fun t x => V (a t x)) ρ :=
      hV.comp_aestronglyMeasurable hm
    rw [cylinder_norm_eq hV' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp),
      cylinder_norm_eq hr.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)]
    exact eLpNorm_congr_ae (heq.mono fun _ h => eLpNorm_congr_ae h)
  rw [he']
  refine (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add
    ((eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans (add_le_add hb ?_)) ?_)
  · rw [eLpNorm_const_smul]
    exact mul_le_mul_right hd _
  · rw [eLpNorm_const_smul]
    exact mul_le_mul_right ((eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans
      (Finset.sum_le_sum fun i _ => hp i)) _

/-- On a bounded three-dimensional `C³` domain and a finite time interval, suppose the
phase fields have a uniform `L²(H³)` bound, converge almost everywhere to a jointly measurable
field, and satisfy the weak chemical identity at almost every time on all `H¹` tests, with
a continuous potential term `V` and fixed real coefficients `B` and `χ`. If the chemical and
nutrient fields are uniformly bounded in cylinder `L²`, the potential terms converge against
every bounded cylinder test. -/
public theorem potential_limit {a b d : ℕ → Field3} {D : ℕ → Idx → Field3}
    (hΩ : IsBoundedC3Domain Ω) (ha : ∀ n, IsBochnerSobolev 3 2 2 Ω T (a n) (D n))
    (hD : ∀ n, bochnerSobolevNorm 3 2 2 Ω T (D n) ≤ C)
    (hb : ∀ n, eLpNorm (Function.uncurry (b n)) 2 (Measure.prod τ σ) ≤ C)
    (hd : ∀ n, eLpNorm (Function.uncurry (d n)) 2 (Measure.prod τ σ) ≤ C)
    (hC : C ≠ ⊤) {V : ℝ → ℝ} (hV : Continuous V) (B χ : ℝ)
    (he : ∀ n, ∀ᵐ t ∂τ, ∀ (ζ : X → ℝ) (P : Idx → X → ℝ), IsSobolevWitness 1 2 Ω ζ P →
      (∫ x in Ω, b n t x * ζ x) = ∫ x in Ω, (V (a n t x) * ζ x +
        B * (∑ i, D n (Pi.single i 1) t x * P (Pi.single i 1) x) - χ * d n t x * ζ x))
    (hu : Measurable (Function.uncurry u))
    (ht : ∀ᵐ y ∂Measure.prod τ σ, Tendsto (fun n => a n y.1 y.2) atTop (𝓝 (u y.1 y.2))) :
    FieldLimit τ σ (fun n t x => V (a n t x)) (fun t x => V (u t x)) := by
  have : IsFiniteMeasure σ := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.2.1.measure_lt_top⟩
  refine fieldLimit_of_ae ?_ (fun n => potential_bound hΩ (ha n) (hD n) (hb n) (hd n)
    hC hV B χ (he n)) (hV.measurable.comp hu) ?_
  · exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hC,
      ENNReal.mul_ne_top (by simp) hC⟩, ENNReal.mul_ne_top (by simp)
      (ENNReal.sum_ne_top.mpr fun _ _ => hC)⟩
  · exact ht.mono fun _ h => (hV.tendsto _).comp h

end Domains.Biology.CancerGenomics.DarcyPermeabilityLimit
