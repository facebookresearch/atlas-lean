/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Kernel
import Mathlib.MeasureTheory.Function.Holder
import MathlibExt.Analysis.PDE.WeakSolutions
import MathlibExt.Analysis.InnerProductSpace.WeakSequentialCompactness
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# One step of the nutrient evolution

The mobilities and the clipped proliferation coefficient are evaluated at the preceding
state. The time step also weights a positive mass term in the potential form.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Step

open MeasureTheory Set Topology Filter Neumann Kernel
open scoped ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

variable {Ω : Set (E 3)} {p : Params} {q h R : ℝ}

/-- A scalar weighted pairing on the spatial `L²` classes. -/
def weighted (a : E 3 → ℝ) (u v : H Ω) := ∫ x in Ω, a x * u x * v x

private theorem weighted_form {a : E 3 → ℝ} (ha : MemLp a ⊤ (volume.restrict Ω)) :
    ∃ B : H Ω →L[ℝ] H Ω →L[ℝ] ℝ, ∀ u v, B u v = weighted a u v := by
  let M : H Ω →L[ℝ] H Ω :=
    (ContinuousLinearMap.mul ℝ ℝ).holderL _ ⊤ 2 2 (ha.toLp _)
  refine ⟨(innerSL ℝ).comp M, fun u v => ?_⟩
  change ⟪M u, v⟫ = _
  apply pairing (u := a * ⇑u) _ EventuallyEq.rfl
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (ha.toLp _) u).trans ?_
  filter_upwards [ha.coeFn_toLp] with x hx
  rw [hx]; rfl

private theorem weighted_le {a : E 3 → ℝ} (ha : MemLp a ⊤ (volume.restrict Ω))
    {c : ℝ} (hc : ∀ x, c ≤ a x) (u : H Ω) : c * ‖u‖ ^ 2 ≤ weighted a u u := by
  have hi : MemLp (fun x => a x * u x) 2 (volume.restrict Ω) := ha.mul (Lp.memLp u)
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul, weighted]
  apply integral_mono ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul c)
    (hi.integrable_mul (Lp.memLp u))
  intro x
  change c * ⟪u x, u x⟫ ≤ a x * u x * u x
  rw [Real.inner_apply, mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (hc _) (sq_nonneg _)

private theorem weighted_sym (a : E 3 → ℝ) (u v : H Ω) : weighted a u v = weighted a v u := by
  exact integral_congr_ae (ae_of_all _ fun x => mul_right_comm _ _ _)

/-- The difference of the two potential values in a pair of graph elements. -/
def gap (Ω : Set (E 3)) : Fields Ω →L[ℝ] H Ω :=
  (value Ω).comp ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => V Ω) 0) -
    (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 2 => V Ω) 1))

/-- Sum of the two squared derivative seminorms. -/
def dissGrad (u : Fields Ω) := dirichlet (u 0) + dirichlet (u 1)

/-- The pair graph norm splits into the state norm and both derivative seminorms. -/
theorem norm_fields (u : Fields Ω) : ‖u‖ ^ 2 = ‖inclusion Ω u‖ ^ 2 + dissGrad u := by
  have he (i) : coord Ω i (inclusion Ω u) = value Ω (u i) :=
    Lp.ext ((coord_ae i _).trans ((inclusion_ae u).mono fun _ hx => hx i))
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, norm_pair, he 0, he 1, norm_sq, norm_sq]
  unfold dissGrad dirichlet
  ring

/-- The frozen form with diffusion weights `a,b`, reaction coefficient `c`, and mass `h`. -/
def diss (a b c : E 3 → ℝ) (h : ℝ) (y v : Fields Ω) : ℝ :=
  (∑ i, weighted a (grad Ω i (y 0)) (grad Ω i (v 0))) +
    (∑ i, weighted b (grad Ω i (y 1)) (grad Ω i (v 1))) + weighted c (gap Ω y) (gap Ω v) +
    h * ⟪inclusion Ω y, inclusion Ω v⟫

set_option maxHeartbeats 1000000 in
-- The two finite gradient sums compose weighted pairings with nested graph projections.
private theorem diss_form {a b c : E 3 → ℝ} (ha : MemLp a ⊤ (volume.restrict Ω))
    (hb : MemLp b ⊤ (volume.restrict Ω)) (hc : MemLp c ⊤ (volume.restrict Ω)) (h : ℝ) :
    ∃ B : Fields Ω →L[ℝ] Fields Ω →L[ℝ] ℝ, ∀ y v, B y v = diss a b c h y v := by
  obtain ⟨A, hA⟩ := weighted_form ha
  obtain ⟨B, hB⟩ := weighted_form hb
  obtain ⟨C, hC⟩ := weighted_form hc
  let D (j : Fin 2) (i : Fin 3) : Fields Ω →L[ℝ] H Ω :=
    (grad Ω i).comp (PiLp.proj 2 (fun _ : Fin 2 => V Ω) j)
  let mass := MathlibExt.Analysis.PDE.WeakSolutions.gradientForm (inclusion Ω)
  refine ⟨(∑ i, A.bilinearComp (D 0 i) (D 0 i)) + (∑ i, B.bilinearComp (D 1 i) (D 1 i)) +
    C.bilinearComp (gap Ω) (gap Ω) + h • mass, fun y v => ?_⟩
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    hA, hB, hC, smul_eq_mul]
  rfl

/-- Pointwise mobility evaluated on the first component of an old state. -/
def atOld (a : ℝ → ℝ) (o : X Ω) (x : E 3) := a (o x 0)

/-- Proliferation evaluated on the old state with upper cutoff `R`. -/
def clip (p : Params) (R : ℝ) (o : X p.Ω) (x : E 3) := min (atOld p.P o x) R

/-- Frozen diffusion and clipped exchange at the old state, with mass coefficient `h`. -/
def frozen (p : Params) (R h : ℝ) (o : X p.Ω) (y v : Fields p.Ω) : ℝ :=
  diss (atOld p.m o) (atOld p.n o) (clip p R o) h y v

private theorem mobility (o : X Ω) {a : ℝ → ℝ} (ha : IsBoundedMobility a) :
    MemLp (atOld a o) ⊤ (volume.restrict Ω) := by
  obtain ⟨hc, l, u, hl, -, hb⟩ := ha
  have h : Continuous fun z : Split.Pair => a (z 0) := hc.comp (PiLp.continuous_apply 2 _ 0)
  refine memLp_top_of_bound (h.comp_aestronglyMeasurable (Lp.aestronglyMeasurable o)) u ?_
  filter_upwards with x
  rw [atOld, Real.norm_eq_abs, abs_of_pos (hl.trans_le (hb _).1)]
  exact (hb _).2

private theorem reaction (hq : p.ExistenceHypotheses q) (hr : 0 ≤ R) (o : X p.Ω) :
    MemLp (clip p R o) ⊤ (volume.restrict p.Ω) ∧ ∀ x, 0 ≤ clip p R o x := by
  obtain ⟨_, -, hp⟩ := hq.source_growth
  have h : Continuous fun z : Split.Pair => min (p.P (z 0)) R :=
    (hq.source_continuous.comp (PiLp.continuous_apply 2 _ 0)).min continuous_const
  have hz (x) : 0 ≤ clip p R o x := le_min (hp _).1 hr
  refine ⟨memLp_top_of_bound (h.comp_aestronglyMeasurable (Lp.aestronglyMeasurable o)) R ?_, hz⟩
  filter_upwards with x
  change ‖clip p R o x‖ ≤ R
  rw [Real.norm_eq_abs, abs_of_nonneg (hz x)]
  exact min_le_right _ _

set_option maxHeartbeats 1500000 in
-- Comparing the expanded pair norm with both sums of scalar forms is costly to elaborate.
/-- Under the existence hypotheses and a nonnegative cutoff, the clipped reaction pairing
is nonnegative. After subtracting that pairing and the signed mass term, the frozen form
bounds a fixed positive multiple of the sum of the squared gradient seminorms, uniformly
in the old state, cutoff, and real mass coefficient. -/
theorem diss_bound (hq : p.ExistenceHypotheses q) :
    ∃ d > (0 : ℝ), ∀ R ≥ (0 : ℝ), ∀ h : ℝ, ∀ o : X p.Ω, ∀ y : Fields p.Ω,
      0 ≤ weighted (clip p R o) (gap p.Ω y) (gap p.Ω y) ∧
      d * dissGrad y + weighted (clip p R o) (gap p.Ω y) (gap p.Ω y) +
        h * ‖inclusion p.Ω y‖ ^ 2 ≤ frozen p R h o y y := by
  obtain ⟨a, _, ha, -, hm⟩ := hq.mobility_m.2
  obtain ⟨b, _, hb, -, hn⟩ := hq.mobility_n.2
  refine ⟨min a b, lt_min ha hb, fun R hr h o y => ?_⟩
  obtain ⟨hc, hp⟩ := reaction hq hr o
  constructor
  · simpa only [zero_mul] using weighted_le hc hp (gap p.Ω y)
  have hl (x) : min a b ≤ atOld p.m o x := (min_le_left a b).trans (hm (o x 0)).1
  have hl' (x) : min a b ≤ atOld p.n o x := (min_le_right a b).trans (hn (o x 0)).1
  have u (i : Fin 3) := weighted_le (mobility o hq.mobility_m) hl (grad p.Ω i (y 0))
  have v (i : Fin 3) := weighted_le (mobility o hq.mobility_n) hl' (grad p.Ω i (y 1))
  have hsum₀ := Finset.sum_le_sum (s := Finset.univ) fun i _ => u i
  have hsum₁ := Finset.sum_le_sum (s := Finset.univ) fun i _ => v i
  rw [← Finset.mul_sum] at hsum₀ hsum₁
  have he := add_le_add hsum₀ hsum₁
  rw [← mul_add] at he
  unfold frozen diss
  rw [real_inner_self_eq_norm_sq]
  exact add_le_add (add_le_add he le_rfl) le_rfl

set_option maxHeartbeats 1500000 in
-- Coercivity identifies the pair graph norm with the mass and gradient terms of the form.
private theorem coercive (hq : p.ExistenceHypotheses q) (hr : 0 ≤ R) (hh : 0 < h) (o : X p.Ω) :
    ∃ B : Fields p.Ω →L[ℝ] Fields p.Ω →L[ℝ] ℝ, IsCoercive B ∧
      (∀ y v, B y v = B v y) ∧ ∀ y v, B y v = frozen p R h o y v := by
  obtain ⟨B, hb⟩ := diss_form (mobility o hq.mobility_m) (mobility o hq.mobility_n)
    (reaction hq hr o).1 h
  refine ⟨B, ?_, ?_, hb⟩
  · obtain ⟨d, hd, he⟩ := diss_bound hq
    refine ⟨min d h, lt_min hd hh, fun y => ?_⟩
    obtain ⟨hn, hle⟩ := he R hr h o y
    rw [show B y y = _ from hb y y]
    refine le_trans ?_ hle
    have hg : 0 ≤ dissGrad y := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [mul_assoc (min d h), ← sq ‖y‖, norm_fields y]
    linarith only [hn, mul_le_mul_of_nonneg_right (min_le_left d h) hg,
      mul_le_mul_of_nonneg_right (min_le_right d h) (sq_nonneg (‖inclusion p.Ω y‖))]
  · intro y v
    refine (hb y v).trans (Eq.trans ?_ (hb v y).symm)
    unfold diss
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_)
      (weighted_sym _ _ _)) (congrArg (h * ·) (real_inner_comm _ _))
    · exact Finset.sum_congr rfl fun _ _ => weighted_sym _ _ _
    · exact Finset.sum_congr rfl fun _ _ => weighted_sym _ _ _

/-- For a positive step and nonnegative cutoff under the existence hypotheses, testing
the frozen form against a second potential costs an arbitrarily small positive multiple
of the dissipation plus the reciprocal multiple of the test's own form value. -/
theorem test_cost (hq : p.ExistenceHypotheses q) (hr : 0 ≤ R) (hh : 0 < h) (o : X p.Ω)
    {ε : ℝ} (he : 0 < ε) (y v : Fields p.Ω) :
    |frozen p R h o y v| ≤ ε * frozen p R h o y y + ε⁻¹ * frozen p R h o v v := by
  have aux {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (B : G →L[ℝ] G →L[ℝ] ℝ) (hb : IsCoercive B) (hs : ∀ u w, B u w = B w u) (a b : G) :
      |B a b| ≤ ε * B a a + ε⁻¹ * B b b := by
    obtain ⟨d, hd, hB⟩ := hb
    have pos (u : G) := (mul_nonneg (mul_nonneg hd.le (norm_nonneg u))
      (norm_nonneg u)).trans (hB u)
    have ha := pos (ε • a + b)
    have hsub := pos (ε • a - b)
    simp only [map_add, map_smul, map_sub, add_apply, smul_apply, sub_apply, smul_eq_mul, hs b a]
      at ha hsub
    rw [abs_le]
    constructor <;> apply le_of_mul_le_mul_left _ he <;>
      simp only [mul_neg, mul_add, mul_inv_cancel_left₀ he.ne'] <;>
      linarith only [ha, hsub, pos b, mul_nonneg (sq_nonneg ε) (pos a)]
  obtain ⟨B, hb, hs, hf⟩ := coercive hq hr hh o
  simpa only [hf] using aux B hb hs y v

/-- The discrete local potential equation, the pair of balances and the full energy
inequality, with stabilization equal to the operator norm of the interaction. -/
structure Balance (m : Model p) (R h : ℝ) (o z : X p.Ω) (y : Fields p.Ω) : Prop where
  /-- The new state has finite energy. -/
  finite : m.Finite z
  /-- The supporting vector field agrees with the sum of the discrete potential,
  the old interaction and the stabilization correction. -/
  potential : Split.Represents m.D (coeff p) z (m.L o - ‖m.L‖ • (z - o) + inclusion p.Ω y)
  /-- Weak balances against all graph tests. -/
  equation : ∀ v, ⟪z - o, inclusion p.Ω v⟫ + h * frozen p R h o y v = 0
  /-- One full step of dissipation and a positive squared-increment term. -/
  decrease : m.energy z + h * frozen p R h o y y + (m.D.δ + ‖m.L‖) / 2 * ‖z - o‖ ^ 2 ≤
    m.energy o

/-- Under the existence hypotheses, any positive step and nonnegative cutoff give a
new state and graph potential satisfying the discrete balance from any finite-energy state. -/
theorem implicit (m : Model p) (hq : p.ExistenceHypotheses q) (hr : 0 ≤ R) (hh : 0 < h)
    (o : X p.Ω) (ho : m.Finite o) : ∃ z y, Balance m R h o z y := by
  have : IsFiniteMeasure (volume.restrict p.Ω) := (domain m.dom).2.1
  obtain ⟨B, hb, hsym, he⟩ := coercive hq hr hh o
  have shift (z : X p.Ω) : 0 ≤ ⟪z, m.L z⟫ + ‖m.L‖ * ‖z‖ ^ 2 := by
    have hl := abs_real_inner_le_norm z (m.L z)
    have hu := mul_le_mul_of_nonneg_left (m.L.le_opNorm z) (norm_nonneg z)
    linarith only [(abs_le.1 (hl.trans hu)).1]
  obtain ⟨z, y, hz, hy, eq, -, de⟩ := Split.step m.D (inclusion p.Ω) m.L o m.coeff_meas
    (norm_nonneg _) hh hb hsym m.L_sym shift ho
  simp only [he] at eq de
  exact ⟨z, y, hz, hy, eq, de⟩

/-! ## Spatial estimates on interior translates -/

open Metric

private def e (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
private def diff (i : Fin 3) (t : ℝ) (u : E 3 → ℝ) (x : E 3) :=
  t⁻¹ * (u (x + t • e i) - u x)

private def strip (Ω : Set (E 3)) (t : ℝ) := Ω \ thickening (2 * t) Ωᶜ

private theorem strip_in (i : Fin 3) {t : ℝ} (ht : 0 < t) (x) (hx : x ∈ strip Ω t)
    (s : ℝ) (hs : s ∈ Icc 0 1) : x + (s * t) • e i ∈ Ω := by
  by_contra h
  apply hx.2
  refine mem_thickening_iff.2 ⟨_, h, ?_⟩
  rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 ht.le)]
  have he : ‖e i‖ = 1 := by simp [e]
  rw [he, mul_one]
  linarith [mul_le_of_le_one_left ht.le hs.2]

private theorem shift_ae {D : Set (E 3)} {b : E 3} (h : ∀ x ∈ D, x + b ∈ Ω)
    {P : E 3 → Prop} (hp : ∀ᵐ x ∂volume.restrict Ω, P x) :
    ∀ᵐ x ∂volume.restrict D, P (x + b) := by
  have mp := (measurePreserving_add_right (volume : Measure (E 3)) b).restrict_preimage_emb
    (Homeomorph.addRight b).measurableEmbedding Ω
  have hl : volume.restrict D ≤ volume.restrict ((fun x => x + b) ⁻¹' Ω) :=
    Measure.restrict_mono_set _ fun x hx => h x hx
  exact ae_mono hl (mp.quasiMeasurePreserving.ae hp)

private theorem shift_map {D : Set (E 3)} {b : E 3} (h : ∀ x ∈ D, x + b ∈ Ω) :
    ∃ T : H Ω →L[ℝ] H D, (∀ u : H Ω, ‖T u‖ ≤ ‖u‖) ∧
      ∀ (u : H Ω) (f : E 3 → ℝ), ⇑u =ᵐ[volume.restrict Ω] f →
        ⇑(T u) =ᵐ[volume.restrict D] fun x => f (x + b) := by
  have mp := (measurePreserving_add_right (volume : Measure (E 3)) b).restrict_preimage_emb
    (Homeomorph.addRight b).measurableEmbedding Ω
  have hl : volume.restrict D ≤ volume.restrict ((fun x => x + b) ⁻¹' Ω) :=
    Measure.restrict_mono_set _ fun x hx => h x hx
  have he : volume.restrict D ≤ (1 : ENNReal) • volume.restrict ((fun x => x + b) ⁻¹' Ω) :=
    by simpa only [one_smul] using hl
  let R : H ((fun x => x + b) ⁻¹' Ω) →L[ℝ] H D := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top he
  have hr : ‖R‖ ≤ 1 := by
    simpa only [R, ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (p := 2) (E := ℝ) ENNReal.one_ne_top he)
  refine ⟨R.comp (Lp.compMeasurePreservingₗᵢ ℝ _ mp).toContinuousLinearMap, fun u => ?_,
    fun u f hu => ?_⟩
  · exact (R.le_opNorm (Lp.compMeasurePreserving _ mp u)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hr).trans_eq (Lp.norm_compMeasurePreserving u mp))
  · exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top he
      (Lp.compMeasurePreserving _ mp u)).trans
      (ae_mono hl ((Lp.coeFn_compMeasurePreserving u mp).trans
        (mp.quasiMeasurePreserving.ae_eq_comp hu)))

private theorem segment_sq {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) (x : E 3)
    {t : ℝ} (ht : 0 < t) : diff i t f x ^ 2 ≤
      ∫ s in Icc (0 : ℝ) 1, partialDeriv i f (x + (s * t) • e i) ^ 2 := by
  let g (s : ℝ) := partialDeriv i f (x + (s * t) • e i)
  have hc : Continuous (partialDeriv i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hg : Continuous g := by unfold g; fun_prop
  have hd (s : ℝ) : HasDerivAt (fun r : ℝ => f (x + (r * t) • e i)) (t * g s) s := by
    have hx : HasDerivAt (fun r : ℝ => x + (r * t) • e i) (t • e i) s := by
      simpa using (((hasDerivAt_id' s).mul_const t).smul_const (e i)).const_add x
    have h := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hx
    rw [map_smul, smul_eq_mul] at h
    exact h
  let a := diff i t f x
  have hi : IntegrableOn g (Icc (0 : ℝ) 1) := hg.continuousOn.integrableOn_compact isCompact_Icc
  have he : ∫ s in Icc (0 : ℝ) 1, g s = a := by
    unfold a diff
    apply mul_left_cancel₀ ht.ne'
    rw [mul_inv_cancel_left₀ ht.ne', ← integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
        ((continuous_const.mul hg).intervalIntegrable _ _)]
    simp
  have hf' : IntegrableOn (fun s => g s ^ 2) (Icc (0 : ℝ) 1) :=
    (hg.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hp := integral_mono ((hi.const_mul (2 * a)).sub' (integrableOn_const
    (μ := volume) (s := Icc (0 : ℝ) 1) (C := a ^ 2) (by simp))) hf'
    (fun s => by dsimp; linarith [sq_nonneg (g s - a)])
  rw [integral_sub (hi.const_mul _) (integrableOn_const (by simp)), integral_const_mul, he,
    setIntegral_const, Real.volume_real_Icc] at hp
  change a ^ 2 ≤ ∫ s in Icc (0 : ℝ) 1, g s ^ 2
  simp only [sub_zero, max_eq_left zero_le_one, one_smul] at hp
  linarith

private theorem segment_l2 {D : Set (E 3)} (hb : Bornology.IsBounded D) (i : Fin 3)
    {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) {t K : ℝ} (ht : 0 < t)
    (hk : ∀ s ∈ Icc (0 : ℝ) 1, ∫ x in D, partialDeriv i f (x + (s * t) • e i) ^ 2 ≤ K) :
    ∫ x in D, diff i t f x ^ 2 ≤ K := by
  let G (x : E 3) (s : ℝ) := partialDeriv i f (x + (s * t) • e i) ^ 2
  have hc : Continuous (partialDeriv i f) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hG : Integrable (Function.uncurry G)
      ((volume.restrict D).prod (volume.restrict (Icc 0 1))) := by
    have h : Continuous (Function.uncurry G) := by unfold Function.uncurry G; fun_prop
    rw [Measure.prod_restrict]
    exact (h.continuousOn.integrableOn_compact (hb.isCompact_closure.prod isCompact_Icc)).mono_set
      (prod_mono subset_closure Subset.rfl)
  calc
    _ ≤ ∫ x in D, ∫ s in Icc (0 : ℝ) 1, G x s :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hG.integral_prod_left
        (ae_of_all _ fun x => segment_sq hf i x ht)
    _ = ∫ s in Icc (0 : ℝ) 1, ∫ x in D, G x s := integral_integral_swap hG
    _ ≤ ∫ _s in Icc (0 : ℝ) 1, K :=
      setIntegral_mono_on hG.integral_prod_right (integrableOn_const (by simp)) measurableSet_Icc hk
    _ = K := by simp [Real.volume_real_Icc]

set_option maxHeartbeats 530000 in
-- Passing the translated norm inequality through the graph closure compares two L² measures.
private theorem norm_shift {D : Set (E 3)} (hΩ : IsBoundedC2Domain Ω) (i : Fin 3)
    {t K : ℝ} (ht : 0 < t) (hD : D ⊆ strip Ω t) (v : V Ω) (hk : 0 ≤ K)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ∫ x in D, grad Ω i v (x + (s * t) • e i) ^ 2 ≤ K ^ 2) :
    IntegrableOn (fun x => diff i t (value Ω v) x ^ 2) D ∧
      ∫ x in D, diff i t (value Ω v) x ^ 2 ≤ K ^ 2 := by
  have hd : D ⊆ Ω := fun x hx => (hD hx).1
  have step (s) (hs : s ∈ Icc (0 : ℝ) 1) (x) (hx : x ∈ D) := strip_in i ht x (hD hx) s hs
  obtain ⟨T, -, hT⟩ := shift_map (D := D) (b := t • e i) (Ω := Ω) fun x hx => by
    simpa using step 1 ⟨zero_le_one, le_rfl⟩ x hx
  obtain ⟨R, -, hR⟩ := shift_map (D := D) (b := 0) (Ω := Ω) fun x hx => by simpa using hd hx
  let L : H Ω →L[ℝ] H D := t⁻¹ • (T - R)
  have rep (u : H Ω) (f : E 3 → ℝ) (hf : ⇑u =ᵐ[volume.restrict Ω] f) :
      ⇑(L u) =ᵐ[volume.restrict D] diff i t f := by
    filter_upwards [Lp.coeFn_smul t⁻¹ (T u - R u), Lp.coeFn_sub (T u) (R u), hT u f hf,
      hR u f hf] with x h₁ h₂ h₃ h₄
    change (t⁻¹ • (T u - R u)) x = _
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, add_zero]; rfl
  have norm (u : H D) (f : E 3 → ℝ) (hf : ⇑u =ᵐ[volume.restrict D] f) :
      ‖u‖ ^ 2 = ∫ x in D, f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, pairing hf hf]; simp only [sq]
  have bound (w : V Ω) : ‖L (value Ω w)‖ ^ 2 ≤ (K + ‖grad Ω i w - grad Ω i v‖) ^ 2 := by
    refine (Neumann.dense hΩ).induction_on (p := fun w =>
      ‖L (value Ω w)‖ ^ 2 ≤ (K + ‖grad Ω i w - grad Ω i v‖) ^ 2) w
      (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
    let u := smooth hΩ.2.1 f
    have hf := smooth_weak hΩ.2.1 f.2
    refine (norm _ _ (rep (value Ω u) _ hf.1.coeFn_toLp)).trans_le
      (segment_l2 (hΩ.2.1.subset hd) i f.2 ht fun s hs => ?_)
    obtain ⟨S, hsle, hS⟩ := shift_map (step s hs)
    have he : ‖S (grad Ω i v)‖ ≤ K := by
      apply nonneg_le_nonneg_of_sq_le_sq hk
      rw [← sq, ← sq K, norm _ _ (hS (grad Ω i v) _ EventuallyEq.rfl)]
      exact hv s hs
    have he' := norm_le_norm_sub_add (S (grad Ω i u)) (S (grad Ω i v))
    rw [← map_sub, add_comm] at he'
    exact (norm _ _ (hS (grad Ω i u) _ (hf.2 i).1.coeFn_toLp)).symm.trans_le
      (pow_le_pow_left₀ (norm_nonneg _) (he'.trans (add_le_add he (hsle _))) 2)
  have b := bound v
  rw [sub_self, norm_zero, add_zero, norm _ _ (rep _ _ EventuallyEq.rfl)] at b
  exact ⟨((Lp.memLp _).ae_eq (rep (value Ω v) _ EventuallyEq.rfl)).integrable_sq, b⟩

private theorem diff_le (hΩ : IsBoundedC2Domain Ω) (i : Fin 3) {t : ℝ} (ht : 0 < t) (v : V Ω) :
    IntegrableOn (fun x => diff i t (value Ω v) x ^ 2) (strip Ω t) ∧
      ∫ x in strip Ω t, diff i t (value Ω v) x ^ 2 ≤ ‖grad Ω i v‖ ^ 2 := by
  refine norm_shift hΩ i ht Subset.rfl v (norm_nonneg _) fun s hs => ?_
  obtain ⟨T, hT, he⟩ := shift_map (fun x hx => strip_in (Ω := Ω) i ht x hx s hs)
  have h := he (grad Ω i v) _ EventuallyEq.rfl
  have hn := pow_le_pow_left₀ (norm_nonneg _) (hT (grad Ω i v)) 2
  rw [← real_inner_self_eq_norm_sq, pairing h h] at hn
  simpa only [sq] using hn

private theorem diff_bdd (hΩ : IsBoundedC2Domain Ω) (i : Fin 3) {t : ℝ} (ht : 0 < t)
    (v : V Ω) {M : ℝ} (hm : 0 ≤ M) (hv : ∀ᵐ x ∂volume.restrict Ω, |grad Ω i v x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (strip Ω t), |diff i t (value Ω v) x| ≤ M := by
  have hb : Bornology.IsBounded (strip Ω t) := hΩ.2.1.subset sdiff_subset
  have : IsFiniteMeasure (volume.restrict (strip Ω t)) := isFiniteMeasure_restrict.2
    hb.measure_lt_top.ne
  have hu := (diff_le hΩ i ht v).1
  have h : (fun x => diff i t (value Ω v) x ^ 2) ≤ᵐ[volume.restrict (strip Ω t)]
      fun _ => M ^ 2 := by
    refine ae_le_of_forall_setIntegral_le hu (integrable_const _) fun A hA _ => ?_
    rw [Measure.restrict_restrict hA]
    let D := A ∩ strip Ω t
    let K := ∫ _x in D, M ^ 2
    have hk : 0 ≤ K := integral_nonneg fun _ => sq_nonneg _
    refine le_trans (norm_shift hΩ i ht (D := D) inter_subset_right v (Real.sqrt_nonneg K)
      (fun s hs => ?_)).2 (Real.sq_sqrt hk).le
    rw [Real.sq_sqrt hk]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      (integrableOn_const (hb.subset (show D ⊆ _ from inter_subset_right)).measure_lt_top.ne) ?_
    filter_upwards [shift_ae (D := D) (fun x hx => strip_in i ht x hx.2 s hs) hv] with x hx
    exact sq_le_sq.2 (hx.trans (le_abs_self _))
  filter_upwards [h] with x hx
  exact (sq_le_sq.1 hx).trans_eq (abs_of_nonneg hm)

/-! ## Identification of interior difference quotients -/

private def dq (i : Fin 3) (t : ℝ) (z : X Ω) (x : E 3) := t⁻¹ • (z (x + t • e i) - z x)

private def back (i : Fin 3) (t : ℝ) (φ : E 3 → ℝ) (x : E 3) :=
  t⁻¹ * (φ (x - t • e i) - φ x)

private theorem translate_test (hΩ : IsBoundedC2Domain Ω) {f : E 3 → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (i : Fin 3) {t : ℝ} (ht : 0 < t)
    {φ : E 3 → ℝ} (hφ : IsTestFunctionOn Ω φ) (hs : tsupport φ ⊆ strip Ω t) :
    (∫ x in Ω, (strip Ω t).indicator (diff i t f) x * φ x) = ∫ x in Ω, f x * back i t φ x := by
  have ho := (domain hΩ).1.measurableSet
  let b := t • e i
  let F := Ω.indicator f
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict ho.nullMeasurableSet).2 hf
  have hg : MemLp φ 2 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  have ha : Integrable (fun x => F (x + b) * φ x) :=
    (hF.comp_measurePreserving (measurePreserving_add_right volume b)).integrable_mul hg
  have hb : Integrable (fun x => F x * φ (x - b)) :=
    hF.integrable_mul (hg.comp_measurePreserving (measurePreserving_sub_right volume b))
  have hc : Integrable (fun x => F x * φ x) := hF.integrable_mul hg
  have he : (∫ x, F (x + b) * φ x) = ∫ x, F x * φ (x - b) := by
    rw [← integral_add_right_eq_self (fun x => F x * φ (x - b)) b]
    simp
  rw [← integral_indicator ho, ← integral_indicator ho]
  calc
    _ = ∫ x, t⁻¹ * (F (x + b) * φ x - F x * φ x) := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases h : x ∈ tsupport φ
      · have h' := hs h
        have hx : x + b ∈ Ω := by simpa [b] using strip_in i ht x h' 1 ⟨zero_le_one, le_rfl⟩
        simp only [F, indicator_of_mem h'.1, indicator_of_mem h', indicator_of_mem hx, diff]
        unfold b; ring
      · rw [indicator_mul_left, image_eq_zero_of_notMem_tsupport h]
        ring
    _ = ∫ x, t⁻¹ * (F x * φ (x - b) - F x * φ x) := by
      rw [integral_const_mul, integral_const_mul, integral_sub ha hc, integral_sub hb hc, he]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [indicator_mul_left]
      unfold F back b
      ring

private theorem limit_test (hΩ : IsBoundedC2Domain Ω) {f : E 3 → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (i : Fin 3) {φ : E 3 → ℝ} (hφ : IsTestFunctionOn Ω φ)
    {t : ℕ → ℝ} (ht : ∀ n, 0 < t n) (hl : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Ω, (strip Ω (t n)).indicator (diff i (t n) f) x * φ x)
      atTop (𝓝 (-(∫ x in Ω, f x * partialDeriv i φ x))) := by
  have ho := (domain hΩ).1
  have : IsFiniteMeasure (volume.restrict Ω) := (domain hΩ).2.1
  have hnorm : ‖e i‖ = 1 := by simp [e]
  obtain ⟨δ, hδ, hsub⟩ := hφ.2.1.isCompact.exists_thickening_subset_open ho hφ.2.2
  obtain ⟨B, hb⟩ := (hφ.2.1.fderiv ℝ).exists_bound_of_continuous
    (hφ.1.continuous_fderiv (by simp))
  have hd := hφ.1.differentiable (by simp)
  have hbound (n : ℕ) (x : E 3) : ‖back i (t n) φ x‖ ≤ B := by
    have h := (convex_univ (𝕜 := ℝ) (E := E 3)).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hd y) (fun z _ => hb z) (mem_univ (x - t n • e i)) (mem_univ x)
    rw [sub_sub_cancel, norm_smul, hnorm, mul_one, Real.norm_of_nonneg (ht n).le,
      norm_sub_rev] at h
    rw [back, norm_mul, norm_inv, Real.norm_of_nonneg (ht n).le, inv_mul_le_iff₀ (ht n), mul_comm]
    exact h
  have hlim (x : E 3) : Tendsto (fun n => back i (t n) φ x) atTop (𝓝 (-partialDeriv i φ x)) := by
    have hm : HasDerivAt (fun u : ℝ => x - u • e i) (-e i) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (e i)).const_sub x
    have hh := (hd _).hasFDerivAt.comp_hasDerivAt 0 hm
    have h0 : Tendsto t atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨hl, Eventually.of_forall fun n => (ht n).ne'⟩
    simpa [back, partialDeriv, Function.comp_def, e] using hh.tendsto_slope_zero.comp h0
  have hl' : Tendsto (fun n => ∫ x in Ω, f x * back i (t n) φ x) atTop
      (𝓝 (∫ x in Ω, f x * -partialDeriv i φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * B) (fun n => ?_)
      (((hf.integrable (by norm_num)).norm).mul_const _) (fun n => ?_) ?_
    · exact hf.aestronglyMeasurable.mul (show Continuous (back i (t n) φ) by
        have := hφ.1.continuous; unfold back; fun_prop).aestronglyMeasurable
    · filter_upwards with x
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hbound n x) (norm_nonneg _)
    · exact ae_of_all _ fun x => (hlim x).const_mul _
  simp only [mul_neg, integral_neg] at hl'
  refine hl'.congr' ?_
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hδ))] with n hn
  refine (translate_test hΩ hf i (ht n) hφ ?_).symm
  intro x hx
  refine ⟨hφ.2.2 hx, fun h => ?_⟩
  obtain ⟨y, hy, hyx⟩ := mem_thickening_iff.1 h
  exact hy (hsub (mem_thickening_iff.2 ⟨x, hx, by rw [dist_comm]; linarith⟩))

/-- Rescaling `WeakSequentialCompactness.exists_subseq_tendsto_inner` gives weak extraction
for a sequence in a real Hilbert space whose squared norms are bounded by `K`. The limit
satisfies the same bound. -/
theorem extract {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (u : ℕ → E) {K : ℝ} (h : ∀ n, ‖u n‖ ^ 2 ≤ K) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ v : E, ‖v‖ ^ 2 ≤ K ∧
      ∀ w, Tendsto (fun n => ⟪u (p n), w⟫) atTop (𝓝 ⟪v, w⟫) := by
  have hk := (sq_nonneg _).trans (h 0)
  let r := K + 1
  have hr : 0 < r := by unfold r; linarith
  have hu (n : ℕ) : ‖r⁻¹ • u n‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le), inv_mul_le_iff₀ hr, mul_one]
    unfold r; nlinarith [h n]
  obtain ⟨p, hp, v, -, hv⟩ := WeakSequentialCompactness.exists_subseq_tendsto_inner
    (𝕜 := ℝ) _ hu
  have he (w : E) : Tendsto (fun n => ⟪u (p n), w⟫) atTop (𝓝 ⟪r • v, w⟫) := by
    rw [real_inner_smul_left]
    simpa only [real_inner_smul_left, mul_inv_cancel_left₀ hr.ne'] using (hv w).const_mul r
  refine ⟨p, hp, r • v, ?_, he⟩
  have hh := le_of_tendsto (he (r • v)) (b := (K + ‖r • v‖ ^ 2) / 2)
    (Eventually.of_forall fun n => by
      have hl := (le_abs_self _).trans (abs_real_inner_le_norm (u (p n)) (r • v))
      linarith only [h (p n), hl, sq_nonneg (‖u (p n)‖ - ‖r • v‖)])
  rw [real_inner_self_eq_norm_sq] at hh
  linarith only [hh]

private theorem weak_partial (hΩ : IsBoundedC2Domain Ω) (z : X Ω) (i : Fin 3) {K : ℝ}
    (h : ∀ t > (0 : ℝ), IntegrableOn (fun x => ‖dq i t z x‖ ^ 2) (strip Ω t) ∧
      ∫ x in strip Ω t, ‖dq i t z x‖ ^ 2 ≤ K) :
    ∃ w : X Ω, ‖w‖ ^ 2 ≤ K ∧ ∀ j, IsWeakPartialDerivOn Ω i (fun x => z x j) (coord Ω j w) := by
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht (n) : 0 < t n := by unfold t; positivity
  have hl : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f (n : ℕ) := (strip Ω (t n)).indicator (dq i (t n) z)
  have hm (n) : MeasurableSet (strip Ω (t n)) :=
    (domain hΩ).1.measurableSet.diff isOpen_thickening.measurableSet
  have hi (n) : MemLp (f n) 2 (volume.restrict Ω) := by
    apply (memLp_indicator_iff_restrict (hm n).nullMeasurableSet).2
    rw [Measure.restrict_restrict_of_subset (show strip Ω (t n) ⊆ Ω from sdiff_subset)]
    have hz := (Lp.stronglyMeasurable z).measurable
    have hd : Measurable (dq i (t n) z) := by
      unfold dq
      exact (measurable_const (a := (t n)⁻¹)).smul ((hz.comp (measurable_id.add
        (measurable_const (a := t n • e i)))).sub hz)
    exact (memLp_two_iff_integrable_sq_norm hd.aestronglyMeasurable).2 (h _ (ht n)).1
  let U (n) := (hi n).toLp _
  have hU (n) : ‖U n‖ ^ 2 ≤ K := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine le_trans (le_of_eq (integral_congr_ae (g := (strip Ω (t n)).indicator
      (fun x => ‖dq i (t n) z x‖ ^ 2)) ?_)) ?_
    · filter_upwards [(hi n).coeFn_toLp] with x hx
      rw [real_inner_self_eq_norm_sq, show U n x = _ from hx]
      by_cases he : x ∈ strip Ω (t n) <;> simp [f, he]
    · rw [integral_indicator (hm n), Measure.restrict_restrict_of_subset
        (show strip Ω (t n) ⊆ Ω from sdiff_subset)]
      exact (h _ (ht n)).2
  obtain ⟨p, hp, w, hw, hweak⟩ := extract U hU
  refine ⟨w, hw, fun j φ hφ => ?_⟩
  let ψ := (test_l2 hφ).toLp _
  have lim := hweak ((coord Ω j).adjoint ψ)
  simp only [ContinuousLinearMap.adjoint_inner_right] at lim
  have test := limit_test hΩ ((Lp.memLp _).ae_eq (coord_ae j z)) i hφ
    (fun n => ht (p n)) (hl.comp hp.tendsto_atTop)
  have eq (n) : ⟪coord Ω j (U (p n)), ψ⟫ = ∫ x in Ω,
      (strip Ω (t (p n))).indicator (diff i (t (p n)) (fun y => z y j)) x * φ x := by
    apply pairing _ (test_l2 hφ).coeFn_toLp
    filter_upwards [coord_ae j (U (p n)), (hi (p n)).coeFn_toLp] with x hx hh
    rw [hx, show U (p n) x = _ from hh]
    by_cases h' : x ∈ strip Ω (t (p n)) <;> simp [f, h', dq, diff]
  have he := tendsto_nhds_unique (lim.congr eq) test
  have hpair : ⟪coord Ω j w, ψ⟫ = ∫ x in Ω, coord Ω j w x * φ x :=
    pairing EventuallyEq.rfl (test_l2 hφ).coeFn_toLp
  rw [← hpair, he, neg_neg]

private theorem graph_of_diff (hΩ : IsBoundedC2Domain Ω) (z : X Ω) (K : Fin 3 → ℝ)
    (h : ∀ i, ∀ t > (0 : ℝ), IntegrableOn (fun x => ‖dq i t z x‖ ^ 2) (strip Ω t) ∧
      ∫ x in strip Ω t, ‖dq i t z x‖ ^ 2 ≤ K i) :
    ∃ v : Fields Ω, inclusion Ω v = z ∧ dissGrad v ≤ ∑ i, K i := by
  choose w hw he using fun i => weak_partial hΩ z i (h i)
  have hu (j : Fin 2) : IsL2WeakGradientOn Ω (fun x => z x j) (fun i => coord Ω j (w i)) :=
    ⟨(Lp.memLp _).ae_eq (coord_ae j z), fun i => ⟨Lp.memLp _, he i j⟩⟩
  let v : Fields Ω := WithLp.toLp 2 (fun j => bundle (hu j))
  refine ⟨v, ?_, ?_⟩
  · apply Lp.ext
    have rep (j : Fin 2) : ⇑(value Ω (v j)) =ᵐ[volume.restrict Ω] fun x => z x j :=
      (hu j).1.coeFn_toLp
    filter_upwards [inclusion_ae v, ae_all_iff.2 rep] with x hx h'
    exact PiLp.ext fun j => (hx j).trans (h' j)
  · have hg (i j) : grad Ω i (v j) = coord Ω j (w i) :=
      Lp.toLp_coeFn (coord Ω j (w i)) (Lp.memLp _)
    unfold dissGrad dirichlet
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hg, hg, ← norm_pair]
    exact hw i

/-! ## The spatial recurrence -/

private def componentCost (u : Fields Ω) (i : Fin 3) :=
  ‖grad Ω i (u 0)‖ ^ 2 + ‖grad Ω i (u 1)‖ ^ 2

private theorem pair_bound (hΩ : IsBoundedC2Domain Ω) (u : Fields Ω) (i : Fin 3)
    {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => ‖dq i t (inclusion Ω u) x‖ ^ 2) (strip Ω t) ∧
      ∫ x in strip Ω t, ‖dq i t (inclusion Ω u) x‖ ^ 2 ≤ componentCost u i := by
  let v := inclusion Ω u
  have h (x) (hx : x ∈ strip Ω t) : x + t • e i ∈ Ω := by
    simpa using strip_in i ht x hx 1 ⟨zero_le_one, le_rfl⟩
  have hl : volume.restrict (strip Ω t) ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ sdiff_subset
  have he : (fun x => ‖dq i t v x‖ ^ 2) =ᵐ[volume.restrict (strip Ω t)]
      fun x => diff i t (value Ω (u 0)) x ^ 2 + diff i t (value Ω (u 1)) x ^ 2 := by
    filter_upwards [ae_mono hl (inclusion_ae u), shift_ae h (inclusion_ae u)] with x hx hy
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [dq, v, PiLp.smul_apply, PiLp.sub_apply, hx, hy, smul_eq_mul, diff]
  obtain ⟨h₀, a⟩ := diff_le hΩ i ht (u 0)
  obtain ⟨h₁, b⟩ := diff_le hΩ i ht (u 1)
  refine ⟨(h₀.add h₁).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add h₀ h₁]
  exact add_le_add a b

private theorem combine {d S Z O Y U W : ℝ} (hd : 0 < d) (hs : 0 ≤ S) (hz : 0 ≤ Z)
    (h : (d + S) * Z ≤ S * O + Y + U + W) :
    (d + S) * Z ^ 2 ≤ S * O ^ 2 + (3 / d) * (Y ^ 2 + U ^ 2 + W ^ 2) := by
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add d, ← mul_assoc d (3 / d), mul_div_cancel₀ _ hd.ne']
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hd.le hz),
    mul_nonneg (mul_nonneg hd.le hs) (sq_nonneg (Z - O)), sq_nonneg (d * Z - (Y + U + W)),
    sq_nonneg (Y - U), sq_nonneg (Y - W), sq_nonneg (U - W)]

private theorem compare (m : Model p) {a b r s : ℝ} {z z' o o' y y' : Split.Pair}
    (ha : ∀ u, m.D.g (p.B * a) u = Split.potentials p (p.B * a) u)
    (hb : ∀ u, m.D.g (p.B * b) u = Split.potentials p (p.B * b) u)
    (h : m.D.g (p.B * a) z + ‖m.L‖ • z = ‖m.L‖ • o + y + axis 0 (p.B * r))
    (h' : m.D.g (p.B * b) z' + ‖m.L‖ • z' = ‖m.L‖ • o' + y' + axis 0 (p.B * s)) :
    (m.D.δ + ‖m.L‖) * ‖z' - z‖ ≤ ‖m.L‖ * ‖o' - o‖ + ‖y' - y‖ + p.B * |s - r| +
      p.B * |b - a| * ‖z‖ := by
  let S := ‖m.L‖
  have he : m.D.g (p.B * b) z = m.D.g (p.B * a) z + axis 0 (p.B * (b - a) * z 0) := by
    rw [ha, hb]
    apply PiLp.ext
    intro j
    fin_cases j <;> simp [Split.potentials, axis, EuclideanSpace.single]
    ring
  have eq : m.D.g (p.B * b) z' + S • z' - (m.D.g (p.B * b) z + S • z) =
      S • (o' - o) + (y' - y) + axis 0 (p.B * (s - r)) - axis 0 (p.B * (b - a) * z 0) := by
    unfold S
    rw [h', he, add_right_comm (m.D.g (p.B * a) z), h, smul_sub, mul_sub p.B s, map_sub]
    abel
  have nh (u : ℝ) : ‖axis 0 u‖ = |u| := by simp [axis, norm_smul]
  have h0 : |z 0| ≤ ‖z‖ := PiLp.norm_apply_le z 0
  refine (Split.expands m.D (p.B * b) S z' z).trans ?_
  rw [eq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ S from norm_nonneg _)]
    · rw [nh, abs_mul, abs_of_pos m.posB]
  · rw [nh, abs_mul, abs_mul, abs_of_pos m.posB]
    exact mul_le_mul_of_nonneg_left h0 (mul_nonneg m.posB.le (abs_nonneg _))

private def convOld (m : Model p) (o : Fields p.Ω) := m.T (coord p.Ω 0 (inclusion p.Ω o))

private theorem pointwise {m : Model p} {o y : Fields p.Ω} {z : X p.Ω}
    (h : Balance m R h (inclusion p.Ω o) z y) (i : Fin 3) {t M : ℝ} (ht : 0 < t)
    (hm : 0 ≤ M) (ha : ∀ᵐ x ∂volume.restrict p.Ω, |grad p.Ω i m.a x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (strip p.Ω t),
      (m.D.δ + ‖m.L‖) * ‖dq i t z x‖ ^ 2 ≤ ‖m.L‖ * ‖dq i t (inclusion p.Ω o) x‖ ^ 2 +
        (3 / m.D.δ) * (‖dq i t (inclusion p.Ω y) x‖ ^ 2 +
          p.B ^ 2 * diff i t (value p.Ω (convOld m o)) x ^ 2 + (p.B * M) ^ 2 * ‖z x‖ ^ 2) := by
  let a := value p.Ω m.a
  let k := value p.Ω (convOld m o)
  let u := inclusion p.Ω o
  let v := inclusion p.Ω y
  let S := ‖m.L‖
  have he : ∀ᵐ x ∂volume.restrict p.Ω,
      (∀ w, m.D.g (p.B * a x) w = Split.potentials p (p.B * a x) w) ∧
      m.D.g (p.B * a x) (z x) + S • z x = S • u x + v x + axis 0 (p.B * k x) := by
    filter_upwards [m.mass_eq, m.local_eq, h.potential, m.conv _ _ (coord_ae 0 u),
      m.L_ae u (coord_ae 0 u), Lp.coeFn_add (m.L u - S • (z - u)) v,
      Lp.coeFn_sub (m.L u) (S • (z - u)), Lp.coeFn_smul S (z - u), Lp.coeFn_sub z u]
      with x hx hd hpot hk hl h₁ h₂ h₃ h₄
    have hL : m.L u x = axis 0 (p.B * k x) := by
      rw [show k x = _ from hk]
      apply PiLp.ext
      intro j
      fin_cases j <;> simp [axis, EuclideanSpace.single, hl.1, hl.2]
    rw [show a x = _ from hx]
    refine ⟨fun w => (hd w).2, ?_⟩
    change m.D.g (coeff p x) (z x) = (m.L u - S • (z - u) + v) x at hpot
    rw [h₁, Pi.add_apply, h₂, Pi.sub_apply, h₃, Pi.smul_apply, h₄, Pi.sub_apply,
      smul_sub, hL] at hpot
    unfold coeff at hpot
    rw [hpot]
    abel
  have hshift (x) (hx : x ∈ strip p.Ω t) : x + t • e i ∈ p.Ω := by
    simpa using strip_in i ht x hx 1 ⟨zero_le_one, le_rfl⟩
  have hd := diff_bdd m.dom i ht m.a hm ha
  have hl : volume.restrict (strip p.Ω t) ≤ volume.restrict p.Ω :=
    Measure.restrict_mono_set _ sdiff_subset
  filter_upwards [ae_mono hl he, shift_ae hshift he, hd] with x hx hx' hdx
  have hc := compare m hx.1 hx'.1 hx.2 hx'.2
  have hb := mul_le_mul_of_nonneg_left hc (inv_nonneg.2 ht.le)
  have hdiff : t⁻¹ * |a (x + t • e i) - a x| ≤ M := by
    unfold diff at hdx
    rw [abs_mul, abs_of_pos (inv_pos.2 ht)] at hdx
    exact hdx
  have hu : (m.D.δ + S) * ‖dq i t z x‖ ≤ S * ‖dq i t u x‖ + ‖dq i t v x‖ +
      p.B * |diff i t k x| + p.B * M * ‖z x‖ := by
    simp only [dq, diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le), abs_mul,
      abs_of_pos (inv_pos.2 ht)]
    unfold S
    linarith only [hb, mul_le_mul_of_nonneg_left hdiff (mul_nonneg m.posB.le (norm_nonneg (z x)))]
  have hh := combine m.D.pos (norm_nonneg _) (norm_nonneg _) hu
  rw [mul_pow p.B, sq_abs, mul_pow (p.B * M)] at hh
  exact hh

set_option maxHeartbeats 600000 in
-- Integrating the pointwise bound combines four different restricted square estimates.
private theorem spatial_bound {m : Model p} {o y : Fields p.Ω} {z : X p.Ω}
    (eq : Balance m R h (inclusion p.Ω o) z y) (i : Fin 3) {M : ℝ} (hm : 0 ≤ M)
    (ha : ∀ᵐ x ∂volume.restrict p.Ω, |grad p.Ω i m.a x| ≤ M) :
    ∀ t > (0 : ℝ), IntegrableOn (fun x => ‖dq i t z x‖ ^ 2) (strip p.Ω t) ∧
      ∫ x in strip p.Ω t, ‖dq i t z x‖ ^ 2 ≤ (‖m.L‖ * componentCost o i +
        (3 / m.D.δ) * (componentCost y i + p.B ^ 2 * ‖grad p.Ω i (convOld m o)‖ ^ 2 +
          (p.B * M) ^ 2 * ‖z‖ ^ 2)) / (m.D.δ + ‖m.L‖) := by
  intro t ht
  let D := strip p.Ω t
  let s := m.D.δ + ‖m.L‖
  let c := 3 / m.D.δ
  have hs : 0 < s := add_pos_of_pos_of_nonneg m.D.pos (norm_nonneg _)
  have hc : 0 ≤ c := div_nonneg (by norm_num) m.D.pos.le
  let O (x : E 3) := ‖dq i t (inclusion p.Ω o) x‖ ^ 2
  let Y (x : E 3) := ‖dq i t (inclusion p.Ω y) x‖ ^ 2
  let J (x : E 3) := diff i t (value p.Ω (convOld m o)) x ^ 2
  let Z (x : E 3) := ‖z x‖ ^ 2
  let G (x : E 3) := ‖m.L‖ * O x + c * (Y x + p.B ^ 2 * J x + (p.B * M) ^ 2 * Z x)
  obtain ⟨ho, hO⟩ := pair_bound m.dom o i ht
  obtain ⟨hy, hY⟩ := pair_bound m.dom y i ht
  obtain ⟨hj, hJ⟩ := diff_le m.dom i ht (convOld m o)
  have hz : IntegrableOn Z p.Ω := (Lp.memLp z).norm.integrable_sq
  have hZ : (∫ x in D, Z x) ≤ ‖z‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    exact setIntegral_mono_set hz (ae_of_all _ fun _ => sq_nonneg _)
      (ae_of_all _ fun _ hx => hx.1)
  have hz' : IntegrableOn Z D := hz.mono_set sdiff_subset
  have hi : IntegrableOn G D := (ho.const_mul _).add
    (((hy.add (hj.const_mul _)).add (hz'.const_mul _)).const_mul _)
  have hd := pointwise eq i ht hm ha
  have hmeas : Measurable (dq i t z) := by
    have h := (Lp.stronglyMeasurable z).measurable
    exact (measurable_const (a := t⁻¹)).smul ((h.comp (measurable_id.add
      (measurable_const (a := t • e i)))).sub h)
  have hle : (fun x => ‖dq i t z x‖ ^ 2) ≤ᵐ[volume.restrict D] fun x => G x / s := by
    filter_upwards [hd] with x hx
    exact (le_div_iff₀ hs).2 (by rw [mul_comm]; exact hx)
  have hf : IntegrableOn (fun x => ‖dq i t z x‖ ^ 2) D := by
    refine (hi.div_const s).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hle] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine ⟨hf, (integral_mono_ae hf (hi.div_const s) hle).trans ?_⟩
  rw [integral_div]
  refine div_le_div_of_nonneg_right ?_ hs.le
  unfold G
  have h₁ : IntegrableOn (fun x => Y x + p.B ^ 2 * J x) D := hy.add (hj.const_mul _)
  have h₂ : IntegrableOn (fun x => Y x + p.B ^ 2 * J x + (p.B * M) ^ 2 * Z x) D :=
    h₁.add (hz'.const_mul _)
  rw [integral_add (ho.const_mul _) (h₂.const_mul c), integral_const_mul, integral_const_mul,
    integral_add h₁ (hz'.const_mul _), integral_add hy (hj.const_mul _),
    integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hO (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hY
      (mul_le_mul_of_nonneg_left hJ (sq_nonneg _)))
      (mul_le_mul_of_nonneg_left hZ (sq_nonneg _))) hc)

set_option maxHeartbeats 850000 in
-- Summation links the three bounds on difference quotients to the pair and scalar graph norms.
/-- Every discrete balance from graph data gives a new graph element. The old squared
gradient enters the estimate with coefficient `‖L‖ / (δ + ‖L‖) < 1`, independently of
the cutoff, step, old and new states, and potential. -/
theorem regular (m : Model p) : ∃ C > (0 : ℝ), ∀ {R h : ℝ} {o y : Fields p.Ω} {z : X p.Ω},
    Balance m R h (inclusion p.Ω o) z y → ∃ v : Fields p.Ω, inclusion p.Ω v = z ∧
      (m.D.δ + ‖m.L‖) * dissGrad v ≤ ‖m.L‖ * dissGrad o +
        C * (dissGrad y + ‖inclusion p.Ω o‖ ^ 2 + ‖z‖ ^ 2) := by
  let M (i : Fin 3) := (eLpNorm (⇑(grad p.Ω i m.a)) ⊤ (volume.restrict p.Ω)).toReal
  have hm (i) : 0 ≤ M i := ENNReal.toReal_nonneg
  have ha (i) : ∀ᵐ x ∂volume.restrict p.Ω, |grad p.Ω i m.a x| ≤ M i := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup (⇑(grad p.Ω i m.a)) (volume.restrict p.Ω)] with x hx
    have e := hx.trans eLpNormEssSup_le_eLpNorm_top
    rw [← ofReal_norm] at e
    have h := ENNReal.toReal_mono (m.mass_deriv i).eLpNorm_lt_top.ne e
    rw [ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs] at h
    exact h
  let A := p.B ^ 2 * ‖m.T‖ ^ 2
  let D := ∑ i, (p.B * M i) ^ 2
  let c := 3 / m.D.δ
  have hc : 0 < c := div_pos (by norm_num) m.D.pos
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨c * (1 + A + D), by positivity, ?_⟩
  intro R h o y z eq
  obtain ⟨v, hv, he⟩ := graph_of_diff m.dom z _ fun i => spatial_bound eq i (hm i) (ha i)
  refine ⟨v, hv, ?_⟩
  have hp : 0 < m.D.δ + ‖m.L‖ := add_pos_of_pos_of_nonneg m.D.pos (norm_nonneg _)
  rw [← Finset.sum_div, le_div_iff₀ hp, mul_comm] at he
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at he
  have hs (u : Fields p.Ω) : ∑ i, componentCost u i = dissGrad u := by
    unfold componentCost dissGrad dirichlet
    rw [Finset.sum_add_distrib]
  rw [hs, hs] at he
  rw [mul_assoc c (1 + A + D)]
  refine he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hc.le))
  have hT : (∑ i, ‖grad p.Ω i (convOld m o)‖ ^ 2) ≤ ‖m.T‖ ^ 2 * ‖inclusion p.Ω o‖ ^ 2 := by
    have he := m.T.le_opNorm (coord p.Ω 0 (inclusion p.Ω o))
    have hb := pow_le_pow_left₀ (norm_nonneg _) he 2
    rw [mul_pow] at hb
    refine le_trans (b := ‖convOld m o‖ ^ 2) ?_ (hb.trans ?_)
    · rw [norm_sq (convOld m o)]; exact le_add_of_nonneg_left (sq_nonneg _)
    · have hx : ‖coord p.Ω 0 (inclusion p.Ω o)‖ ^ 2 ≤ ‖inclusion p.Ω o‖ ^ 2 :=
        (le_add_of_nonneg_right (sq_nonneg ‖coord p.Ω 1 (inclusion p.Ω o)‖)).trans_eq
          (norm_pair (inclusion p.Ω o)).symm
      exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have hg : 0 ≤ dissGrad y := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hle := mul_le_mul_of_nonneg_left hT (sq_nonneg p.B)
  rw [← mul_assoc] at hle
  change dissGrad y + p.B ^ 2 * _ + D * ‖z‖ ^ 2 ≤ _
  linarith only [hle, mul_nonneg hA hg, mul_nonneg hD hg,
    mul_nonneg hD (sq_nonneg ‖inclusion p.Ω o‖), mul_nonneg hA (sq_nonneg ‖z‖),
    sq_nonneg ‖inclusion p.Ω o‖, sq_nonneg ‖z‖]

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Step
