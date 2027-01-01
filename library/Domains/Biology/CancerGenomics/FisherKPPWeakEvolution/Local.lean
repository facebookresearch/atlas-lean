/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Linear
public import Domains.Biology.CancerGenomics.FisherKPPWeakEvolution.Domain
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the variational evolution to the Fisher–KPP cylinder

We first identify spatial slices of square-integrable fields with Bochner paths.
An exceptional null set of times may be changed to recover a prescribed continuous
representative without altering the cylinder class.
-/

noncomputable section

namespace Domains.Biology.CancerGenomics.FisherKPPWeakEvolution

open MeasureTheory Filter Set Function Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy

variable {d : ℕ} {Ω : Set (E d)} {T : ℝ}

section Slices

variable {α : Type} [MeasurableSpace α] {μ : Measure α} {ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [SecondCountableTopology (Lp ℝ 2 μ)]

omit [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
private lemma measurable_path {G : ℝ → Lp ℝ 2 μ}
    (h : ∀ z, AEMeasurable (fun t => ⟪G t, z⟫) ν) : AEStronglyMeasurable G ν := by
  borelize ↥(Lp ℝ 2 μ)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq (Lp ℝ 2 μ)
  let e : Lp ℝ 2 μ → ℕ → ℝ := fun x n => ⟪x, d n⟫
  have hc : Continuous e := continuous_pi fun _ => continuous_id.inner continuous_const
  have hi : Injective e := by
    intro x y hxy
    have he : (fun z => ⟪x, z⟫) = fun z => ⟪y, z⟫ :=
      hd.equalizer (continuous_const.inner continuous_id) (continuous_const.inner continuous_id) hxy
    exact ext_inner_right ℝ (congrFun he)
  exact ((hc.measurableEmbedding hi).aemeasurable_comp_iff.mp
    (aemeasurable_pi_iff.mpr fun n => h (d n))).aestronglyMeasurable

private lemma field_to_path {f : ℝ × α → ℝ} (hf : MemLp f 2 (ν.prod μ)) :
    ∃ G : Lp (Lp ℝ 2 μ) 2 ν, (∀ᵐ t ∂ν, G t =ᵐ[μ] fun x => f (t, x)) ∧
      ‖G‖ = ‖hf.toLp f‖ := by
  classical
  let g := fun t x => f (t, x)
  have hs := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hs' : ∀ᵐ t ∂ν, MemLp (g t) 2 μ := by
    filter_upwards [hs.prod_right_ae, hf.aestronglyMeasurable.prodMk_left] with t hi hm
    exact (memLp_two_iff_integrable_sq hm).mpr hi
  let u := fun t => if ht : MemLp (g t) 2 μ then ht.toLp (g t) else 0
  have hu : ∀ᵐ t ∂ν, u t =ᵐ[μ] g t := hs'.mono fun t ht => by
    simpa only [u, ht, ↓reduceDIte] using ht.coeFn_toLp
  have hm : AEStronglyMeasurable u ν := by
    apply measurable_path
    intro z
    have H := (hf.aestronglyMeasurable.mul ((Lp.memLp z).comp_snd ν).aestronglyMeasurable)
    refine H.integral_prod_right'.aemeasurable.congr ?_
    filter_upwards [hu] with t ht
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp [RCLike.inner_apply, hx, g, mul_comm]
  have hsq : (fun t => ∫ x, f (t, x) ^ 2 ∂μ) =ᵐ[ν] fun t => ‖u t‖ ^ 2 := by
    filter_upwards [hu] with t ht
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ht] with x hx
    simp [hx, g, sq]
  have hmem := (memLp_two_iff_integrable_sq_norm hm).mpr (hs.integral_prod_left.congr hsq)
  refine ⟨hmem.toLp u, ?_, ?_⟩
  · filter_upwards [hmem.coeFn_toLp, hu] with t ht he
    rw [ht]; exact he
  · apply le_antisymm <;> apply le_of_sq_le_sq _ (norm_nonneg _)
    all_goals
      have hleft : ‖hmem.toLp u‖ ^ 2 = ∫ t, ‖u t‖ ^ 2 ∂ν := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hmem.coeFn_toLp] with t ht
        rw [ht, real_inner_self_eq_norm_sq]
      have hright : ‖hf.toLp f‖ ^ 2 = ∫ p, f p ^ 2 ∂ν.prod μ := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with p hp
        simp [hp, sq]
      rw [hleft, hright, integral_prod _ hs, integral_congr_ae hsq]

private lemma slice_iso (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ J : Lp ℝ 2 (ν.prod μ) →ₗᵢ[ℝ] Lp (Lp ℝ 2 μ) 2 ν,
      ∀ f, ∀ᵐ t ∂ν, J f t =ᵐ[μ] fun x => f (t, x) := by
  choose G hG hnorm using fun f : Lp ℝ 2 (ν.prod μ) => field_to_path (Lp.memLp f)
  refine ⟨{ toFun := G
            map_add' := ?_
            map_smul' := ?_
            norm_map' := ?_ }, hG⟩
  · intro x y
    apply Lp.ext
    filter_upwards [hG (x + y), hG x, hG y, Lp.coeFn_add (G x) (G y),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_add x y)] with t ht hx hy ht' hxy
    rw [ht', Pi.add_apply]
    apply Lp.ext
    exact ht.trans ((show (fun a => (x + y) (t, a)) =ᵐ[μ] _ from hxy).trans
      ((hx.add hy).symm.trans (Lp.coeFn_add _ _).symm))
  · intro c x
    apply Lp.ext
    filter_upwards [hG (c • x), hG x, Lp.coeFn_smul c (G x),
      Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c x)] with t ht hx ht' hcx
    rw [RingHom.id_apply, ht', Pi.smul_apply]
    apply Lp.ext
    filter_upwards [ht, hx, hcx, Lp.coeFn_smul c (G x t)] with a ha hb hc hd
    simp only [ha, hc, hd, Pi.smul_apply, hb]
  · intro f
    change ‖G f‖ = ‖f‖
    simpa only [Lp.toLp_coeFn] using hnorm f

omit [SecondCountableTopology (Lp ℝ 2 μ)] in
private lemma indicator_slices {J : Lp ℝ 2 (ν.prod μ) →ₗᵢ[ℝ] Lp (Lp ℝ 2 μ) 2 ν}
    (hJ : ∀ f, ∀ᵐ t ∂ν, J f t =ᵐ[μ] fun x => f (t, x))
    (c : Lp ℝ 2 μ) {s : Set ℝ} (hs : MeasurableSet s) (hν : ν s < ⊤) :
    (Lp.simpleFunc.indicatorConst 2 hs hν.ne c : Lp (Lp ℝ 2 μ) 2 ν) ∈ range J := by
  let p : Set (ℝ × α) := Prod.fst ⁻¹' s
  have h := ((Lp.memLp c).comp_snd ν).indicator (s := p) (measurable_fst hs).nullMeasurableSet
  let f := h.toLp _
  refine ⟨f, ?_⟩
  rw [Lp.simpleFunc.coe_indicatorConst]
  apply Lp.ext
  filter_upwards [hJ f, Measure.ae_ae_of_ae_prod h.coeFn_toLp,
    indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hν.ne) (c := c)] with t ht he hi
  rw [hi]
  apply Lp.ext
  filter_upwards [ht, he, Lp.coeFn_zero ℝ 2 μ] with x hx hx' h0
  change f (t, x) = p.indicator (fun q => c q.2) (t, x) at hx'
  by_cases hs' : t ∈ s <;> simp only [hx, hx', p, indicator, mem_preimage, hs', ↓reduceIte,
    h0, Pi.zero_apply]

private lemma joint_class (G : Lp (Lp ℝ 2 μ) 2 ν) :
    ∃ f : Lp ℝ 2 (ν.prod μ), ∀ᵐ t ∂ν, G t =ᵐ[μ] fun x => f (t, x) := by
  obtain ⟨J, hJ⟩ := slice_iso (μ := μ) ν
  have h : ∀ u, u ∈ range J := by
    refine Lp.induction (p := 2) (μ := ν) (by norm_num) (fun u => u ∈ range J)
      (fun c _ hs hν => indicator_slices hJ c hs hν) ?_ J.isometry.isClosedEmbedding.isClosed_range
    rintro f g hf hg _ ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, hx, hy]⟩
  obtain ⟨f, rfl⟩ := h G
  exact ⟨f, hJ f⟩

/-- For finite time and spatial measures with second-countable spatial `L²`, every
square-integrable `L²` path has a jointly a.e. measurable, square-integrable real
representative agreeing with each prescribed spatial class, including exceptional times. -/
public theorem joint_representative {y : ℝ → Lp ℝ 2 μ} (hy : MemLp y 2 ν) :
    ∃ f : ℝ → α → ℝ, MemLp (uncurry f) 2 (ν.prod μ) ∧ ∀ t, f t =ᵐ[μ] y t := by
  classical
  obtain ⟨g, hg⟩ := joint_class (hy.toLp y)
  let S := {t | (fun x => g (t, x)) =ᵐ[μ] y t}
  have hS : ∀ᵐ t ∂ν, t ∈ S := by
    filter_upwards [hg, hy.coeFn_toLp] with t ht he
    rw [he] at ht
    exact ht.symm
  let f := fun t x => if t ∈ S then g (t, x) else y t x
  refine ⟨f, (Lp.memLp g).ae_eq ?_, fun t => ?_⟩
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hS] with p hp
    simp [f, uncurry, hp]
  · by_cases h : t ∈ S
    · simpa [f, h] using (show (fun x => g (t, x)) =ᵐ[μ] y t from h)
    · simp [f, h]

/-- For finite time and space measures and second-countable spatial `L²`, there is a
linear isometric equivalence from real cylinder fields to spatial `L²` paths taking
almost every slice to its spatial class. -/
public theorem cylinder_equiv (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ J : Lp ℝ 2 (ν.prod μ) ≃ₗᵢ[ℝ] Lp (Lp ℝ 2 μ) 2 ν,
      ∀ f, ∀ᵐ t ∂ν, J f t =ᵐ[μ] fun r => f (t, r) := by
  obtain ⟨J, hJ⟩ := slice_iso (μ := μ) ν
  have hs : Surjective J := by
    intro y
    obtain ⟨f, hf⟩ := joint_class y
    refine ⟨f, Lp.ext ?_⟩
    filter_upwards [hJ f, hf] with t ht ht'
    exact Lp.ext (ht.trans ht'.symm)
  exact ⟨LinearIsometryEquiv.ofSurjective J hs, hJ⟩

end Slices

/-- The time and spatial `L²` spaces use the finite exponent `2`. -/
public scoped instance twoFinite : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩

/-! ### Weak gradient representatives -/

/-- The time and spatial product measure on the open cylinder. -/
public abbrev cylinder (Ω : Set (E d)) (T : ℝ) := (times T).prod (volume.restrict Ω)

/-- By `Measure.prod_restrict`, the cylinder product measure equals the restricted volume. -/
public theorem cylinder_eq (Ω : Set (E d)) (T : ℝ) :
    cylinder Ω T = volume.restrict (Ioo 0 T ×ˢ Ω) := Measure.prod_restrict _ _

/-- The value and gradient fields represent the corresponding energy coordinates for
almost every time, up to almost-everywhere equality on `Ω`. -/
@[expose] public def SliceData (v : Lp (V Ω) 2 (times T)) (u : ℝ → E d → ℝ)
    (Du : Fin d → ℝ → E d → ℝ) : Prop :=
  ∀ᵐ t ∂times T, coord Ω none (v t) =ᵐ[volume.restrict Ω] u t ∧
    ∀ i, coord Ω (some i) (v t) =ᵐ[volume.restrict Ω] Du i t

private lemma path_coordinates (hΩ : IsSmoothBoundedDomain Ω) {v : ℝ → V Ω}
    (hv : ∀ j, MemLp (fun t => coord Ω j (v t)) 2 (times T)) : MemLp v 2 (times T) := by
  borelize ↥(H Ω) (V Ω)
  have hme := (coord Ω none).continuous.measurableEmbedding
    (coord_injective hΩ.hasSmoothBoundary.isOpen)
  have hm : AEMeasurable v (times T) := hme.aemeasurable_comp_iff.mp
    (hv none).aestronglyMeasurable.aemeasurable
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  have hi (j) := (memLp_two_iff_integrable_sq_norm (hv j).aestronglyMeasurable).mp (hv j)
  simp_rw [norm_sq_energy]
  exact (hi none).add (integrable_finsetSum _ fun j _ => hi (some j))

/-- A weak gradient on the cylinder of a smooth bounded domain determines a
square-integrable energy path with the given spatial data. -/
public theorem gradient_path (hΩ : IsSmoothBoundedDomain Ω) {u : ℝ → E d → ℝ}
    {Du : Fin d → ℝ → E d → ℝ} (h : IsSpatialWeakGradient Ω T u Du) :
    ∃ v : Lp (V Ω) 2 (times T), SliceData v u Du := by
  classical
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have h0 := h.memLp
  have h1 := h.grad_memLp
  rw [← cylinder_eq] at h0
  simp_rw [← cylinder_eq] at h1
  obtain ⟨y, hy, -⟩ := field_to_path h0
  choose Y hY _ using fun i => field_to_path (h1 i)
  have he : ∀ᵐ t ∂times T, ∃ w : V Ω, coord Ω none w = y t ∧
      ∀ i, coord Ω (some i) w = Y i t := by
    filter_upwards [hy, ae_all_iff.mpr hY, h.isWeakPartialDerivOn] with t ht ht' hw
    have hmt : MemLp (u t) 2 (volume.restrict Ω) := (Lp.memLp (y t)).ae_eq ht
    have hmt' (i) : MemLp (Du i t) 2 (volume.restrict Ω) := (Lp.memLp (Y i t)).ae_eq (ht' i)
    obtain ⟨w, hv, hd⟩ := exists_energy hmt hmt' hw
    exact ⟨w, Lp.ext (hv.trans ht.symm), fun i => Lp.ext ((hd i).trans (ht' i).symm)⟩
  let S := fun t => ∃ w : V Ω, coord Ω none w = y t ∧ ∀ i, coord Ω (some i) w = Y i t
  let v := fun t => if ht : S t then ht.choose else 0
  have hv : ∀ᵐ t ∂times T, coord Ω none (v t) = y t ∧ ∀ i, coord Ω (some i) (v t) = Y i t := by
    filter_upwards [he] with t ht
    have hst : S t := ht
    simpa only [v, hst, ↓reduceDIte] using hst.choose_spec
  have hm : MemLp v 2 (times T) := by
    apply path_coordinates hΩ
    rintro (_ | i)
    · exact (Lp.memLp y).ae_eq (hv.mono fun _ ht => ht.1.symm)
    · exact (Lp.memLp (Y i)).ae_eq (hv.mono fun _ ht => (ht.2 i).symm)
  refine ⟨hm.toLp v, ?_⟩
  filter_upwards [hm.coeFn_toLp, hy, ae_all_iff.mpr hY, hv] with t he hu hd ht
  rw [he, ht.1]
  exact ⟨hu, fun i => by rw [ht.2]; exact hd i⟩

private lemma slices_gradient {v : Lp (V Ω) 2 (times T)} {u : ℝ → E d → ℝ}
    {Du : Fin d → ℝ → E d → ℝ} (hu : MemLp (uncurry u) 2 (cylinder Ω T))
    (hd : ∀ i, MemLp (uncurry (Du i)) 2 (cylinder Ω T)) (h : SliceData v u Du) :
    IsSpatialWeakGradient Ω T u Du := by
  refine ⟨by rwa [← cylinder_eq], fun i => by rw [← cylinder_eq]; exact hd i, ?_⟩
  filter_upwards [h] with t ht
  intro i φ hφ
  have he := (v t).property i φ hφ
  exact (integral_congr_ae (ht.1.symm.mul (EventuallyEq.rfl (f := partialDeriv i φ)))).trans
    (he.trans (congrArg Neg.neg (integral_congr_ae
      ((ht.2 i).mul (EventuallyEq.rfl (f := φ))))))

/-- A path in spatial `L²` agreeing almost everywhere with the values of an energy path on
a smooth bounded domain has a weak-gradient representative realizing every slice. -/
public theorem path_gradient (hΩ : IsSmoothBoundedDomain Ω) {v : Lp (V Ω) 2 (times T)}
    {y : ℝ → H Ω}
    (he : ∀ᵐ t ∂times T, y t = coord Ω none (v t)) :
    ∃ u Du, IsSpatialWeakGradient Ω T u Du ∧ SliceData v u Du ∧
      ∀ t, u t =ᵐ[volume.restrict Ω] y t := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hy : MemLp y 2 (times T) := ((coord Ω none).comp_memLp v).ae_eq
    (show _ =ᵐ[times T] y from he.mono fun _ ht => ht.symm)
  obtain ⟨u, hu, hue⟩ := joint_representative hy
  choose Du hd hde using fun i => joint_representative ((coord Ω (some i)).comp_memLp v)
  have hs : SliceData v u Du := he.mono fun t ht =>
    ⟨by rw [← ht]; exact (hue t).symm, fun i => (hde i t).symm⟩
  exact ⟨u, Du, slices_gradient hu hd hs, hs, hue⟩

/-- On a smooth bounded domain a square-integrable cylinder field with spatial slices
agreeing almost everywhere with the values of a square-integrable energy path admits
an `L²` weak spatial gradient. -/
public theorem gradient_of_values (hΩ : IsSmoothBoundedDomain Ω) {u : ℝ → E d → ℝ}
    (hu : MemLp (uncurry u) 2 (cylinder Ω T)) (v : Lp (V Ω) 2 (times T))
    (hv : ∀ᵐ t ∂times T, coord Ω none (v t) =ᵐ[volume.restrict Ω] u t) :
    ∃ Du, IsSpatialWeakGradient Ω T u Du := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  choose Du hd hde using fun i => joint_representative ((coord Ω (some i)).comp_memLp v)
  exact ⟨Du, slices_gradient hu hd (v := v)
    (hv.mono fun t ht => ⟨ht, fun i => (hde i t).symm⟩)⟩

/-! ### The diffusion form -/

/-- The Riesz representative of the weak diffusion form, with equality of all pairings. -/
@[expose] public def HasForm (Ω : Set (E d)) (D : E d → ℝ) (A : V Ω →L[ℝ] V Ω) : Prop :=
  ∀ v w, ⟪A v, w⟫ = ∑ i, ∫ x in Ω, D x * coord Ω (some i) v x * coord Ω (some i) w x

set_option maxHeartbeats 600000 in
-- The weighted multiplication map is lifted through two nested `Lp` coercions.
private lemma form_exists {D : E d → ℝ} (hd : MemLp D ⊤ (volume.restrict Ω)) :
    ∃ A, HasForm Ω D A := by
  let m := ContinuousLinearMap.mul ℝ ℝ
  let μ := volume.restrict Ω
  let B : H Ω →L[ℝ] H Ω := m.holderL μ ⊤ 2 2 (hd.toLp D)
  let G := fun i : Fin d => coord Ω (some i)
  let A := ∑ i, (G i).adjoint ∘L B ∘L G i
  refine ⟨A, fun v w => ?_⟩
  unfold A
  rw [_root_.sum_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ⟪(G i).adjoint (B (G i v)), w⟫ = _
  rw [adjoint_inner_left, L2.inner_def]
  have he : B (G i v) =ᵐ[μ] fun x => hd.toLp D x * G i v x :=
    m.coeFn_holder (r := 2) (hd.toLp D) (G i v)
  apply integral_congr_ae
  filter_upwards [he, hd.coeFn_toLp] with x hx hdx
  simp only [RCLike.inner_apply, hx, hdx, conj_trivial, G]
  ring

private lemma form_lower {D : E d → ℝ} {d₀ : ℝ} (hd : IsAdmissibleDiffusivity Ω D d₀)
    (v : V Ω) (i : Fin d) :
    d₀ * ‖coord Ω (some i) v‖ ^ 2 ≤
      ∫ x in Ω, D x * coord Ω (some i) v x * coord Ω (some i) v x := by
  let w := coord Ω (some i) v
  have hh : ‖w‖ ^ 2 = ∫ x in Ω, w x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp [sq]
  change d₀ * ‖w‖ ^ 2 ≤ _
  rw [hh, ← integral_const_mul]
  have hi := (Lp.memLp w).integrable_sq
  have hm : MemLp (D * ⇑w) 2 (volume.restrict Ω) := hd.memLp_top.mul (Lp.memLp w)
  refine integral_mono_ae (hi.const_mul _) (hm.integrable_mul (Lp.memLp w)) ?_
  filter_upwards [hd.le_ae] with x hx
  change d₀ * w x ^ 2 ≤ D x * w x * w x
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

/-- The form for an admissible diffusivity with positive lower bound `d₀` is symmetric,
nonnegative and controls the gradient with comparison constant `1/d₀`. -/
public theorem diffusion_exists {D : E d → ℝ} {d₀ : ℝ} (hd : IsAdmissibleDiffusivity Ω D d₀) :
    ∃ A, HasForm Ω D A ∧ Diffusion (coord Ω none) A d₀⁻¹ := by
  obtain ⟨A, hA⟩ := form_exists hd.memLp_top
  have hp := hd.pos
  have lb (v : V Ω) : d₀ * (∑ i, ‖coord Ω (some i) v‖ ^ 2) ≤ ⟪v, A v⟫ := by
    rw [real_inner_comm, hA, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => form_lower hd v i
  refine ⟨A, hA, inv_nonneg.mpr hp.le, fun v w => ?_, fun v => ?_, fun v => ?_⟩
  · rw [real_inner_comm (A w) v, hA, hA]
    exact Finset.sum_congr rfl fun i _ => integral_congr_ae
      (Eventually.of_forall fun x => by dsimp; ring)
  · exact le_trans (by positivity) (lb v)
  · rw [norm_sq_energy]
    exact add_le_add le_rfl ((le_inv_mul_iff₀ hp).mpr (lb v))

/-! ### Smooth tests on the cylinder -/

private def dt (φ : ℝ → E d → ℝ) (t : ℝ) (x : E d) := deriv (fun s => φ s x) t

private def part (φ : ℝ → E d → ℝ) (i : Fin d) (t : ℝ) := partialDeriv i (φ t)

private lemma test_part {φ : ℝ → E d → ℝ} (hφ : IsSpaceTimeTestFunction T φ) :
    IsSpaceTimeTestFunction T (dt φ) ∧ ∀ i, IsSpaceTimeTestFunction T (part φ i) := by
  have hd := hφ.1.differentiable (by simp)
  have h (v : ℝ × E d) : IsSpaceTimeTestFunction T
      (fun t x => fderiv ℝ (uncurry φ) (t, x) v) := by
    refine ⟨(hφ.1.fderiv_right (by simp)).clm_apply contDiff_const,
      hφ.2.1.fderiv_apply ℝ v, (tsupport_fderiv_apply_subset ℝ v).trans hφ.2.2⟩
  constructor
  · convert! h (1, 0) using 1
    funext t x
    have h1 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E d)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact ((hd (t, x)).hasFDerivAt.comp_hasDerivAt t h1).deriv
  · intro i
    convert! h (0, EuclideanSpace.single i 1) using 1
    funext t x
    have h1 : HasFDerivAt (fun y : E d => (t, y)) (ContinuousLinearMap.inr ℝ ℝ (E d)) x :=
      hasFDerivAt_prodMk_right t x
    have hh : HasFDerivAt (φ t) ((fderiv ℝ (uncurry φ) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (E d))) x := (hd (t, x)).hasFDerivAt.comp x h1
    simp [part, partialDeriv, hh.fderiv]

private lemma test_zero {φ : ℝ → E d → ℝ} (hφ : IsSpaceTimeTestFunction T φ)
    {t : ℝ} (ht : t ∉ Ioo 0 T) (x : E d) : φ t x = 0 :=
  image_eq_zero_of_notMem_tsupport (f := uncurry φ) (x := (t, x)) fun h => ht (hφ.2.2 h).1

private lemma test_L2 {φ : ℝ → E d → ℝ} (hφ : IsSpaceTimeTestFunction T φ) :
    MemLp (uncurry φ) 2 (cylinder Ω T) :=
  hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1

private lemma test_path (hΩ : IsSmoothBoundedDomain Ω) {φ : ℝ → E d → ℝ}
    (hφ : IsSpaceTimeTestFunction T φ) :
    ∃ z : ℝ → V Ω, MemLp z 2 (times T) ∧ ∀ t, Represents (z t) (φ t) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hs (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (φ t) :=
    hφ.1.comp (show ContDiff ℝ (⊤ : ℕ∞) (fun x : E d => (t, x)) from
      contDiff_const.prodMk contDiff_id)
  choose z hz using fun t => smooth_energy hΩ.isBounded (hs t)
  refine ⟨z, path_coordinates hΩ ?_, hz⟩
  have hcoord (j : Option (Fin d)) (g : ℝ → E d → ℝ) (hg : IsSpaceTimeTestFunction T g)
      (he : ∀ t, coord Ω j (z t) =ᵐ[volume.restrict Ω] g t) :
      MemLp (fun t => coord Ω j (z t)) 2 (times T) := by
    obtain ⟨u, hu, -⟩ := field_to_path (test_L2 (Ω := Ω) hg)
    exact (Lp.memLp u).ae_eq (hu.mono fun t ht => Lp.ext (ht.trans (he t).symm))
  rintro (_ | i)
  · exact hcoord _ _ hφ fun t => (hz t).2.1
  · exact hcoord _ _ ((test_part hφ).2 i) fun t => (hz t).2.2 i

private lemma test_increment (hΩ : IsSmoothBoundedDomain Ω) {φ : ℝ → E d → ℝ}
    (hφ : IsSpaceTimeTestFunction T φ) {z z' : ℝ → V Ω}
    (hz : ∀ t, Represents (z t) (φ t)) (hm : MemLp z' 2 (times T))
    (hz' : ∀ t, Represents (z' t) (dt φ t)) : Primitive T z z' := by
  have ho := hΩ.hasSmoothBoundary.isOpen
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  intro a b ha hab hb
  have hs : volume.restrict (Ioc a b) ≤ times T := by
    rw [times, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl
  have hi := (hm.integrable one_le_two).mono_measure hs
  apply coord_injective ho
  rw [map_sub, ← (coord Ω none).integral_comp_comm hi]
  apply ext_inner_left ℝ
  intro v
  rw [← integral_inner ((coord Ω none).integrable_comp hi) v]
  let F := fun t x => dt φ t x * v x
  have hF : Integrable (uncurry F) ((volume.restrict (Ioc a b)).prod (volume.restrict Ω)) := by
    have hsub := (test_L2 (Ω := Ω) (test_part hφ).1).mono_measure
      (Measure.prod_mono hs (le_refl (volume.restrict Ω)))
    exact hsub.integrable_mul ((Lp.memLp v).comp_snd (volume.restrict (Ioc a b)))
  have H (x) : (∫ t in Ioc a b, F t x) = (φ b x - φ a x) * v x := by
    have hd : Differentiable ℝ (fun s => φ s x) :=
      (hφ.1.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const x))
    have hc : Continuous (fun s => dt φ s x) :=
      (test_part hφ).1.1.continuous.comp (continuous_id.prodMk continuous_const)
    unfold F
    rw [integral_mul_const, ← intervalIntegral.integral_of_le hab]
    exact congrArg (· * v x) (intervalIntegral.integral_deriv_eq_sub (fun s _ => hd s)
      (hc.intervalIntegrable _ _))
  refine Eq.trans ?_ ((integral_integral_swap hF).symm.trans ?_)
  · rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (coord Ω none (z b)) (coord Ω none (z a)),
      (hz b).2.1, (hz a).2.1] with x he hb' ha'
    simp only [RCLike.inner_apply, he, Pi.sub_apply, hb', ha', H, conj_trivial]
  · refine integral_congr_ae ?_
    filter_upwards with t
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hz' t).2.1] with x hx
    simp [F, RCLike.inner_apply, hx]

private lemma test_energy {φ : ℝ → E d → ℝ} (hφ : IsSpaceTimeTestFunction T φ)
    {z : ℝ → V Ω} (hz : ∀ t, Represents (z t) (φ t)) :
    (∫ p in Ioo 0 T ×ˢ Ω, φ p.1 p.2 ^ 2 + ∑ i, partialDeriv i (φ p.1) p.2 ^ 2) =
      ∫ t, ‖z t‖ ^ 2 ∂times T := by
  have hu : Integrable (fun p : ℝ × E d => φ p.1 p.2 ^ 2) (cylinder Ω T) :=
    (test_L2 hφ).integrable_sq
  have hi (i) : Integrable (fun p : ℝ × E d => partialDeriv i (φ p.1) p.2 ^ 2) (cylinder Ω T) :=
    (test_L2 ((test_part hφ).2 i)).integrable_sq
  have H (w : H Ω) (u : E d → ℝ) (h : w =ᵐ[volume.restrict Ω] u) :
      (∫ x in Ω, u x ^ 2) = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    simp [hx, sq]
  rw [← cylinder_eq]
  refine (integral_prod _ (hu.add (integrable_finsetSum Finset.univ fun i _ => hi i))).trans ?_
  apply integral_congr_ae
  filter_upwards [hu.prod_right_ae, ae_all_iff.mpr (fun i => (hi i).prod_right_ae)] with t ht hd
  dsimp only [Pi.add_apply]
  rw [integral_add ht (integrable_finsetSum _ (fun i _ => hd i)),
    integral_finsetSum _ (fun i _ => hd i), norm_sq_energy, H _ _ (hz t).2.1]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => H _ _ ((hz t).2.2 i))

private lemma time_pairing {w g z z' : ℝ → V Ω} (hg : MemLp g 2 (times T))
    (hw : Primitive T w g) (hz : MemLp z' 2 (times T)) (h : Primitive T z z')
    (h0 : z 0 = 0) (h1 : z T = 0) (hT : 0 < T) :
    (∫ t, ⟪w t, z' t⟫ ∂times T) = -(∫ t, ⟪g t, z t⟫ ∂times T) := by
  have hgi := hg.integrable one_le_two
  have hzi := hz.integrable one_le_two
  have hk := triangle_integral hgi hzi
  have he : (∫ t, ⟪w 0, z' t⟫ ∂times T) = 0 := by
    rw [integral_inner hzi, times, ← integral_Ioc_eq_integral_Ioo, ← h 0 T le_rfl hT.le le_rfl,
      h0, h1, sub_zero, inner_zero_right]
  have hI : Integrable (fun t => ⟪w t, z' t⟫) (times T) := by
    have hc : ContinuousOn w (Icc 0 T) := by
      have h' : ContinuousOn (fun t => w 0 + ∫ s in Ioc 0 t, g s) (Icc 0 T) :=
        continuousOn_const.add (primitive_integral hgi).2
      exact h'.congr fun t ht => sub_eq_iff_eq_add'.mp (hw 0 t le_rfl ht.1 ht.2)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine (hzi.norm.const_mul C).mono' (((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioo).inner hzi.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (hC t (Ioo_subset_Icc_self ht)) (norm_nonneg _))
  refine Eq.trans ?_ (hk.trans ?_)
  · conv_lhs => rw [← sub_zero (∫ t, ⟪w t, z' t⟫ ∂times T), ← he,
      ← integral_sub hI (hzi.const_inner (w 0))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← hw 0 t le_rfl ht.1.le ht.2.le, inner_sub_left]
  · rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [← h t T ht.1.le ht.2.le le_rfl, h1, zero_sub, inner_neg_right]

private lemma tested_derivative (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    {u : ℝ → E d → ℝ} {y : ℝ → H Ω} (hu : MemLp (uncurry u) 2 (cylinder Ω T))
    (hy : ∀ᵐ t ∂times T, y t =ᵐ[volume.restrict Ω] u t)
    {g : ℝ → V Ω} (hg : MemLp g 2 (times T))
    (hw : Primitive T (fun t => (coord Ω none).adjoint (y t)) g)
    {φ : ℝ → E d → ℝ} (hφ : IsSpaceTimeTestFunction T φ) {z : ℝ → V Ω}
    (hz : ∀ t, Represents (z t) (φ t)) :
    (∫ p in Ioo 0 T ×ˢ Ω, u p.1 p.2 * dt φ p.1 p.2) =
      -(∫ t, ⟪g t, z t⟫ ∂times T) := by
  obtain ⟨z', hm, hz'⟩ := test_path hΩ (test_part hφ).1
  have he (t) (ht : t ∉ Ioo 0 T) : z t = 0 := by
    apply coord_injective hΩ.hasSmoothBoundary.isOpen
    rw [map_zero]
    refine Lp.ext ((hz t).2.1.trans ?_)
    simp_rw [show φ t = 0 from funext (test_zero hφ ht)]
    exact (Lp.coeFn_zero _ _ _).symm
  have htp := time_pairing hg hw hm (test_increment hΩ hφ hz hm hz') (he _ (by simp))
    (he _ (by simp)) hT
  refine Eq.trans ?_ htp
  rw [← cylinder_eq]
  refine (integral_prod (fun p : ℝ × E d => u p.1 p.2 * dt φ p.1 p.2)
    (hu.integrable_mul (test_L2 (test_part hφ).1))).trans ?_
  apply integral_congr_ae
  filter_upwards [hy] with t ht
  rw [adjoint_inner_left, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ht, (hz' t).2.1] with x hx hx'
  simp [RCLike.inner_apply, hx, hx', mul_comm]

private lemma derivative_bound (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    {u : ℝ → E d → ℝ} {y : ℝ → H Ω} (hu : MemLp (uncurry u) 2 (cylinder Ω T))
    (hy : ∀ᵐ t ∂times T, y t =ᵐ[volume.restrict Ω] u t)
    {g : ℝ → V Ω} (hg : MemLp g 2 (times T))
    (hw : Primitive T (fun t => (coord Ω none).adjoint (y t)) g) :
    ∃ C : ℝ, ∀ φ, IsSpaceTimeTestFunction T φ →
      |∫ p in Ioo 0 T ×ˢ Ω, u p.1 p.2 * dt φ p.1 p.2| ≤
        C * Real.sqrt (∫ p in Ioo 0 T ×ˢ Ω,
          φ p.1 p.2 ^ 2 + ∑ i, partialDeriv i (φ p.1) p.2 ^ 2) := by
  refine ⟨‖hg.toLp g‖, fun φ hφ => ?_⟩
  obtain ⟨z, hm, hz⟩ := test_path hΩ hφ
  have H : ⟪hg.toLp g, hm.toLp z⟫ = ∫ t, ⟪g t, z t⟫ ∂times T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hm.coeFn_toLp] with t ht ht'
    rw [ht, ht']
  have hn : ‖hm.toLp z‖ ^ 2 = ∫ t, ‖z t‖ ^ 2 ∂times T := by
    refine (real_inner_self_eq_norm_sq (hm.toLp z)).symm.trans ?_
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with t ht
    rw [ht, real_inner_self_eq_norm_sq]
  rw [tested_derivative hΩ hT hu hy hg hw hφ hz, abs_neg, ← H, test_energy hφ hz,
    ← hn, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg (hm.toLp z))]
  exact abs_real_inner_le_norm (hg.toLp g) (hm.toLp z)

/-! ### Converting between the two formulations -/

variable {D u₀ : E d → ℝ} {A : V Ω →L[ℝ] V Ω} {F : ℝ → E d → ℝ → ℝ}
    {v f : Lp (V Ω) 2 (times T)} {u : ℝ → E d → ℝ} {Du : Fin d → ℝ → E d → ℝ}
    {y : ℝ → H Ω}

/-- The forcing path represents the pointwise reaction against every energy test at
almost every time. The reaction itself must be integrable on the cylinder. -/
@[expose] public def Forcing (F : ℝ → E d → ℝ → ℝ) (u : ℝ → E d → ℝ)
    (f : Lp (V Ω) 2 (times T)) : Prop :=
  Integrable (fun p => F p.1 p.2 (u p.1 p.2)) (cylinder Ω T) ∧
  ∀ᵐ t ∂times T, ∀ z : V Ω, ⟪f t, z⟫ = ∫ x in Ω, F t x (u t x) * coord Ω none z x

private def TestEq (Ω : Set (E d)) (T : ℝ) (D : E d → ℝ) (F : ℝ → E d → ℝ → ℝ)
    (u : ℝ → E d → ℝ) (Du : Fin d → ℝ → E d → ℝ) (φ : ℝ → E d → ℝ) : Prop :=
  ∫ p in Ioo 0 T ×ˢ Ω, (-u p.1 p.2 * dt φ p.1 p.2 +
      D p.2 * ∑ i, Du i p.1 p.2 * partialDeriv i (φ p.1) p.2) =
    ∫ p in Ioo 0 T ×ˢ Ω, F p.1 p.2 (u p.1 p.2) * φ p.1 p.2

private lemma diffusion_pairing (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (hu : IsSpatialWeakGradient Ω T u Du) (hv : SliceData v u Du)
    {φ : ℝ → E d → ℝ} (hφ : IsSpaceTimeTestFunction T φ)
    {z : ℝ → V Ω} (hz : ∀ t, Represents (z t) (φ t)) :
    let p := fun p : ℝ × E d => D p.2 * ∑ i, Du i p.1 p.2 * partialDeriv i (φ p.1) p.2
    Integrable p (cylinder Ω T) ∧ (∫ q, p q ∂cylinder Ω T) = ∫ t, ⟪A (v t), z t⟫ ∂times T := by
  let p := fun i (q : ℝ × E d) => D q.2 * Du i q.1 q.2 * partialDeriv i (φ q.1) q.2
  have hi (i) : Integrable (p i) (cylinder Ω T) := by
    have hd : MemLp (uncurry (Du i)) 2 (cylinder Ω T) := by
      rw [cylinder_eq]; exact hu.grad_memLp i
    have hm : MemLp ((fun q : ℝ × E d => D q.2) * uncurry (Du i)) 2 (cylinder Ω T) :=
      (hD.comp_snd _).mul hd
    exact hm.integrable_mul (test_L2 ((test_part hφ).2 i))
  have hp : Integrable (fun q : ℝ × E d => D q.2 *
      ∑ i, Du i q.1 q.2 * partialDeriv i (φ q.1) q.2) (cylinder Ω T) := by
    simp_rw [Finset.mul_sum, ← mul_assoc]
    exact integrable_finsetSum _ fun i _ => hi i
  refine ⟨hp, (integral_prod _ hp).trans ?_⟩
  apply integral_congr_ae
  filter_upwards [hv, ae_all_iff.mpr fun i => (hi i).prod_right_ae] with t ht hit
  rw [hA]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hit i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  apply integral_congr_ae
  filter_upwards [ht.2 i, (hz t).2.2 i] with x hx hx'
  rw [hx, hx']

private lemma reaction_pairing (hf : Forcing F u f) {φ : ℝ → E d → ℝ}
    (hφ : IsSpaceTimeTestFunction T φ) {z : ℝ → V Ω} (hz : ∀ t, Represents (z t) (φ t)) :
    (∫ p, F p.1 p.2 (u p.1 p.2) * φ p.1 p.2 ∂cylinder Ω T) = ∫ t, ⟪f t, z t⟫ ∂times T := by
  have hi : Integrable (fun p => F p.1 p.2 (u p.1 p.2) * φ p.1 p.2) (cylinder Ω T) :=
    hf.1.mul_of_top_left (hφ.1.continuous.memLp_top_of_hasCompactSupport hφ.2.1 _)
  refine (integral_prod _ hi).trans ?_
  apply integral_congr_ae
  filter_upwards [hf.2] with t ht
  rw [ht]
  apply integral_congr_ae
  filter_upwards [(hz t).2.1] with x hx
  rw [hx]

private lemma test_iff (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (hu : IsSpatialWeakGradient Ω T u Du) (hv : SliceData v u Du) (hf : Forcing F u f)
    {φ : ℝ → E d → ℝ} (hφ : IsSpaceTimeTestFunction T φ) {z : ℝ → V Ω}
    (hm : MemLp z 2 (times T)) (hz : ∀ t, Represents (z t) (φ t)) :
    TestEq Ω T D F u Du φ ↔ (∫ p in Ioo 0 T ×ˢ Ω, u p.1 p.2 * dt φ p.1 p.2) =
      -(∫ t, ⟪f t - A (v t), z t⟫ ∂times T) := by
  obtain ⟨hi, he⟩ := diffusion_pairing hD hA hu hv hφ hz
  have h0 : MemLp (uncurry u) 2 (cylinder Ω T) := by rw [cylinder_eq]; exact hu.memLp
  have ht : Integrable (fun p => -(u p.1 p.2 * dt φ p.1 p.2)) (cylinder Ω T) :=
    (h0.integrable_mul (test_L2 (test_part hφ).1)).neg
  have hpair {p : ℝ → V Ω} (hp : MemLp p 2 (times T)) :
      Integrable (fun t => ⟪p t, z t⟫) (times T) := by
    refine (hp.norm.integrable_mul hm.norm).mono'
      (hp.aestronglyMeasurable.inner hm.aestronglyMeasurable) ?_
    filter_upwards with t using norm_inner_le_norm _ _
  have hA' : MemLp (fun t => A (v t)) 2 (times T) := A.comp_memLp v
  unfold TestEq
  simp only [neg_mul, inner_sub_left]
  rw [← cylinder_eq, integral_add ht hi, integral_neg, he, reaction_pairing hf hφ hz,
    integral_sub (hpair (Lp.memLp f)) (hpair hA')]
  constructor <;> intro h <;> linarith

private lemma continuous_classes (hy : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t) :
    ContinuousOn y (Icc 0 T) ↔ ∀ s ∈ Icc 0 T,
      Tendsto (fun t => eLpNorm (u t - u s) 2 (volume.restrict Ω)) (𝓝[Icc 0 T] s) (𝓝 0) := by
  unfold ContinuousOn ContinuousWithinAt
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact eLpNorm_congr_ae ((hy t ht).symm.sub (hy s hs).symm)

/-- A variational evolution on a smooth bounded domain, for a bounded diffusivity with
form `A`, gives the Neumann weak formulation on the cylinder for `T > 0`. The value and
weak gradient fields must represent the energy coordinates almost everywhere, the forcing
must represent the integrable reaction, each closed-interval slice must represent the
trace, and the initial data must represent the initial vector. -/
public theorem weak_of_evolution (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    {x : H Ω} (hx : u₀ =ᵐ[volume.restrict Ω] x) (he : Evolution (coord Ω none) A T x f v y)
    (hu : IsSpatialWeakGradient Ω T u Du) (hv : SliceData v u Du) (hf : Forcing F u f)
    (hy : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t) :
    IsNeumannWeakSolutionWith Ω D F u₀ T u Du := by
  have hm : MemLp (uncurry u) 2 (cylinder Ω T) := by rw [cylinder_eq]; exact hu.memLp
  have hye : ∀ᵐ t ∂times T, y t =ᵐ[volume.restrict Ω] u t :=
    (ae_restrict_mem measurableSet_Ioo).mono fun t ht => (hy t (Ioo_subset_Icc_self ht)).symm
  have hg : MemLp (fun t => f t - A (v t)) 2 (times T) := (Lp.memLp f).sub (A.comp_memLp v)
  refine ⟨hu, ?_, derivative_bound hΩ hT hm hye hg he.equation,
    fun t ht => (Lp.memLp (y t)).ae_eq (hy t ht).symm, (continuous_classes hy).mp he.cont,
    ?_, ?_, fun φ hφ => ?_⟩
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn he.cont
    refine ⟨ENNReal.ofReal C, ENNReal.ofReal_ne_top, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [eLpNorm_congr_ae (hy t (Ioo_subset_Icc_self ht)), ← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC t (Ioo_subset_Icc_self ht))
  · have h0 := hy 0 ⟨le_rfl, hT.le⟩
    rw [he.initial] at h0
    exact h0.trans hx.symm
  · rw [IntegrableOn, ← cylinder_eq]
    exact hf.1
  · obtain ⟨z, hzm, hz⟩ := test_path hΩ hφ
    exact (test_iff hD hA hu hv hf hφ hzm hz).mpr
      (tested_derivative hΩ hT hm hye hg he.equation hφ hz)

private lemma separated_test
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (hu : IsNeumannWeakSolutionWith Ω D F u₀ T u Du) (hv : SliceData v u Du)
    (hf : Forcing F u f) (hy : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t)
    {w : V Ω} {ψ : E d → ℝ} (hw : Represents w ψ) (hs : HasCompactSupport ψ)
    {η : ℝ → ℝ} (hη : TimeTest T η) :
    (∫ t in Ioo 0 T, deriv η t * ⟪(coord Ω none).adjoint (y t), w⟫) =
      -(∫ t in Ioo 0 T, η t * ⟪f t - A (v t), w⟫) := by
  let φ := fun t x => η t * ψ x
  have hφ : IsSpaceTimeTestFunction T φ := by
    have hp : tsupport (uncurry φ) ⊆ tsupport η ×ˢ tsupport ψ := by
      apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
      intro p h
      have h' : η p.1 * ψ p.2 ≠ 0 := h
      exact ⟨subset_tsupport η (left_ne_zero_of_mul h'),
        subset_tsupport ψ (right_ne_zero_of_mul h')⟩
    exact ⟨(hη.1.comp contDiff_fst).mul (hw.1.comp contDiff_snd),
      (IsCompact.prod hη.2.1 hs).of_isClosed_subset (isClosed_tsupport _) hp,
      fun q hq => ⟨hη.2.2 (hp hq).1, mem_univ _⟩⟩
  let z := fun t => η t • w
  have hm : MemLp z 2 (times T) :=
    ((hη.1.continuous.smul continuous_const).memLp_of_hasCompactSupport hη.2.1.smul_right)
  have hz (t) : Represents (z t) (φ t) := by
    refine ⟨contDiff_const.mul hw.1, ?_, fun i => ?_⟩
    · unfold z
      rw [map_smul]
      exact (Lp.coeFn_smul _ _).trans (hw.2.1.const_smul (η t))
    · unfold z
      rw [map_smul]
      refine (Lp.coeFn_smul _ _).trans ?_
      filter_upwards [hw.2.2 i] with x hx
      simp only [Pi.smul_apply, hx, partialDeriv, φ,
        fderiv_const_mul (hw.1.differentiable (by simp) x), smul_apply, smul_eq_mul]
  have H := (test_iff hD hA hu.spatialWeakGradient hv hf hφ hm hz).mp (hu.weak_eq φ hφ)
  have h0 : MemLp (uncurry u) 2 (cylinder Ω T) := by
    rw [cylinder_eq]; exact hu.spatialWeakGradient.memLp
  have ht : Integrable (fun p => u p.1 p.2 * dt φ p.1 p.2) (cylinder Ω T) :=
    h0.integrable_mul (test_L2 (test_part hφ).1)
  rw [← cylinder_eq] at H
  refine Eq.trans ?_ (H.trans ?_)
  · refine Eq.trans ?_ (integral_prod _ ht).symm
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
    rw [adjoint_inner_left, L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hy t (Ioo_subset_Icc_self hmem), hw.2.1] with x hx hx'
    simp only [hx, hx', RCLike.inner_apply, conj_trivial, dt, φ,
      deriv_mul_const (hη.1.differentiable (by simp) t)]
    ring
  · congr 1
    apply integral_congr_ae
    filter_upwards with t using real_inner_smul_right (f t - A (v t)) w (η t)

/-- Conversely, a weak Neumann solution on a smooth bounded domain with `T > 0` obeys the
integrated variational equation for a bounded diffusivity with form `A`, whenever its
spatial data, trace, initial data and reaction are represented by the specified paths. -/
public theorem evolution_of_weak (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (hu : IsNeumannWeakSolutionWith Ω D F u₀ T u Du) (hv : SliceData v u Du)
    (hf : Forcing F u f) (hy : ∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t)
    {x : H Ω} (hx : u₀ =ᵐ[volume.restrict Ω] x) : Evolution (coord Ω none) A T x f v y := by
  have hc := (continuous_classes hy).mpr hu.continuous_slice
  have hg : MemLp (fun t => f t - A (v t)) 2 (times T) := (Lp.memLp f).sub (A.comp_memLp v)
  have hw := (coord Ω none).adjoint.continuous.comp_continuousOn hc
  refine ⟨hc, ?_, Lp.ext (((hy 0 ⟨le_rfl, hT.le⟩).symm.trans hu.initial).trans hx),
    primitive_of_tests hT hw (hg.integrable one_le_two) ?_⟩
  · filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    exact Lp.ext ((hy _ (Ioo_subset_Icc_self hmem)).symm.trans ht.1.symm)
  intro w η hη
  have h0 : Integrable (fun t => deriv η t • (coord Ω none).adjoint (y t)) (times T) :=
    (((hη.1.continuous_deriv (by simp)).continuousOn.smul hw).integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have h1 : Integrable (fun t => η t • (f t - A (v t))) (times T) := by
    have he : MemLp η 2 (times T) := hη.1.continuous.memLp_of_hasCompactSupport hη.2.1
    exact memLp_one_iff_integrable.mp (he.smul hg)
  have heq (a : V Ω) : (∫ t in Ioo 0 T, deriv η t * ⟪(coord Ω none).adjoint (y t), a⟫) =
      ⟪a, ∫ t, deriv η t • (coord Ω none).adjoint (y t) ∂times T⟫ := by
    rw [← integral_inner h0]
    apply integral_congr_ae
    filter_upwards with t
    simp only [real_inner_comm a]
    exact (real_inner_smul_right a _ _).symm
  have heq' (a : V Ω) : (∫ t in Ioo 0 T, η t * ⟪f t - A (v t), a⟫) =
      ⟪a, ∫ t, η t • (f t - A (v t)) ∂times T⟫ := by
    rw [← integral_inner h1]
    apply integral_congr_ae
    filter_upwards with t
    simp only [real_inner_comm a]
    exact (real_inner_smul_right a _ _).symm
  rw [heq, heq']
  let L := ∫ t, deriv η t • (coord Ω none).adjoint (y t) ∂times T
  let M := ∫ t, η t • (f t - A (v t)) ∂times T
  have he : IsClosed {q : V Ω | ⟪q, L⟫ = -⟪q, M⟫} := isClosed_eq
    (continuous_id.inner continuous_const) (continuous_id.inner continuous_const).neg
  refine closure_minimal ?_ he (dense_smooth hΩ w)
  rintro a ⟨ψ, ha, hs⟩
  change ⟪a, ∫ t, deriv η t • (coord Ω none).adjoint (y t) ∂times T⟫ =
    -⟪a, ∫ t, η t • (f t - A (v t)) ∂times T⟫
  rw [← heq, ← heq']
  exact separated_test hD hA hu hv hf hy ha hs hη

/-! ### Local solutions -/

variable {a : ℝ → E d → ℝ} {K B d₀ : ℝ}

private lemma energy_estimate {x : H Ω} (h : Evolution (coord Ω none) A T x f v y)
    (hA : Diffusion (coord Ω none) A K) (hT : T ∈ Ioc 0 1) {L : ℝ} (hx : ‖x‖ ≤ L) :
    EnergyBound (coord Ω none) v ((4 + 2 * K) * (L + ‖f‖)) := by
  have hK := hA.nonneg
  have le : (4 + 2 * K) * (‖x‖ + ‖f‖) ≤ (4 + 2 * K) * (L + ‖f‖) := by gcongr
  obtain ⟨hl, hu⟩ := h.bound hA hT
  refine ⟨hl.trans le, ?_⟩
  filter_upwards [h.val, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  rw [← ht]
  exact (hu t (Ioo_subset_Icc_self hmem)).trans le

private lemma solve_paths (hΩ : IsSmoothBoundedDomain Ω) (hT : T ∈ Ioc 0 1)
    (hD : Diffusion (coord Ω none) A d₀⁻¹) (x : H Ω) (hx : ‖x‖ ≤ K) :
    ∃ S : Lp (V Ω) 2 (times T) → Lp (V Ω) 2 (times T),
      (∀ f, ∃ y, Evolution (coord Ω none) A T x f (S f) y) ∧
      (∀ f, EnergyBound (coord Ω none) (S f) ((4 + 2 * d₀⁻¹) * (K + ‖f‖))) ∧
      ∀ f g, EnergyBound (coord Ω none) (S f - S g) ((4 + 2 * d₀⁻¹) * ‖f - g‖) := by
  have ho := hΩ.hasSmoothBoundary.isOpen
  choose S Y hS using exists_evolution (coord_injective ho) (dense_coord hΩ.isBounded ho) hD hT x
  refine ⟨S, fun f => ⟨Y f, hS f⟩, fun f => energy_estimate (hS f) hD hT hx, fun f g => ?_⟩
  have h := (hS f).sub (hS g)
  have h0 : ‖x - x‖ ≤ 0 := by simp
  simpa only [zero_add] using energy_estimate h hD hT h0

private lemma fisher_integrable (hΩ : IsSmoothBoundedDomain Ω)
    (ha : MemLp (uncurry a) ⊤ (cylinder Ω T)) (hu : MemLp (uncurry u) 2 (cylinder Ω T)) :
    Integrable (fun p => a p.1 p.2 * u p.1 p.2 * (1 - u p.1 p.2)) (cylinder Ω T) := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  have hm : MemLp (uncurry a * uncurry u) 2 (cylinder Ω T) := ha.mul hu
  exact hm.integrable_mul ((memLp_const (1 : ℝ)).sub hu)

private lemma assemble (hΩ : IsSmoothBoundedDomain Ω) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (ha : MemLp (uncurry a) ⊤ (cylinder Ω T)) (h0 : MemLp u₀ 2 (volume.restrict Ω))
    (he : Evolution (coord Ω none) A T (h0.toLp u₀) f v y)
    (h : ∀ᵐ t ∂times T, ∀ z, ⟪f t, z⟫ = ∫ x in Ω,
      a t x * coord Ω none (v t) x * (1 - coord Ω none (v t) x) * coord Ω none z x) :
    ∃ u, IsFisherKPPWeakSolution Ω D a u₀ T u := by
  obtain ⟨u, Du, hu, hv, hy⟩ := path_gradient hΩ he.val
  refine ⟨u, Du, weak_of_evolution hΩ hT hD hA h0.coeFn_toLp.symm he hu hv ?_ (fun t _ => hy t)⟩
  refine ⟨fisher_integrable hΩ ha (by rw [cylinder_eq]; exact hu.memLp), ?_⟩
  filter_upwards [hv, h] with t ht h'
  intro z
  refine (h' z).trans (integral_congr_ae ?_)
  filter_upwards [ht.1] with x hx
  rw [hx]

/-- On a smooth bounded domain in dimension at most three, the Fisher–KPP equation has
a Neumann weak solution on every sufficiently short positive time interval. Its horizon
is uniform over admissible diffusivities with lower bound `d₀ > 0`, growth rates in
`L^∞` on the cylinder with magnitude at most `B ≥ 0` almost everywhere and initial data
of spatial `L²` norm at most `ENNReal.ofReal K`. No sign condition is needed here. -/
public theorem local_existence (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3)
    (hd₀ : 0 < d₀) (K : ℝ) (hB : 0 ≤ B) :
    ∃ δ > 0, ∀ T ∈ Ioc 0 δ, ∀ (D : E d → ℝ) (a : ℝ → E d → ℝ) (u₀ : E d → ℝ),
      IsAdmissibleDiffusivity Ω D d₀ → MemLp (uncurry a) ⊤ (cylinder Ω T) →
      (∀ᵐ p ∂cylinder Ω T, |a p.1 p.2| ≤ B) → MemLp u₀ 2 (volume.restrict Ω) →
      eLpNorm u₀ 2 (volume.restrict Ω) ≤ ENNReal.ofReal K →
      ∃ u, IsFisherKPPWeakSolution Ω D a u₀ T u := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨s, hs⟩ := exists_fifth hΩ hd
  obtain ⟨k, hk⟩ := smooth_energy hΩ.isBounded (contDiff_const (c := (1 : ℝ)))
  obtain ⟨δ, hδ, H⟩ := exists_reaction_fixed_point (K := (ENNReal.ofReal K).toReal)
    (D := 4 + 2 * d₀⁻¹) hs hk.2.1 hB (by positivity)
  refine ⟨min δ 1, lt_min hδ zero_lt_one, fun T hT D a u₀ hD ha hb h0 hK => ?_⟩
  obtain ⟨A, hA, hdiff⟩ := diffusion_exists hD
  have ht : (times T).real univ ≤ δ := by
    simpa [times, measureReal_def, hT.1.le] using hT.2.trans (min_le_left _ _)
  have hnorm : ‖h0.toLp u₀‖ ≤ (ENNReal.ofReal K).toReal := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hK
  obtain ⟨S, hS, hbound, hdif⟩ := solve_paths hΩ ⟨hT.1, hT.2.trans (min_le_right _ _)⟩
    hdiff (h0.toLp u₀) hnorm
  obtain ⟨f, -, hf⟩ := H (times T) ht (uncurry a) ha.aestronglyMeasurable hb S hbound hdif
  obtain ⟨y, hy⟩ := hS f
  exact assemble hΩ hT.1 hD.memLp_top hA ha h0 hy hf

set_option maxHeartbeats 500000 in
-- Converting the bilinear pairing combines the time and space `Lp` quotient coercions.
/-- On a smooth bounded domain of dimension at most three for `T > 0`, bounded growth,
bounded diffusivity with form `A`, and `L²` initial data, every weak Fisher–KPP solution
has a variational lift. Its trace agrees with every slice on `[0,T]` in `L²` and the
forcing represents the reaction at almost every time. -/
public theorem lift_fisher (hΩ : IsSmoothBoundedDomain Ω) (hd : d ≤ 3) (hT : 0 < T)
    (hD : MemLp D ⊤ (volume.restrict Ω)) (hA : HasForm Ω D A)
    (ha : MemLp (uncurry a) ⊤ (cylinder Ω T)) (h0 : MemLp u₀ 2 (volume.restrict Ω))
    (hu : IsFisherKPPWeakSolution Ω D a u₀ T u) :
    ∃ (v f : Lp (V Ω) 2 (times T)) (y : ℝ → H Ω),
      Evolution (coord Ω none) A T (h0.toLp u₀) f v y ∧
      (∀ t ∈ Icc 0 T, u t =ᵐ[volume.restrict Ω] y t) ∧
      Forcing (fun t x w => a t x * w * (1 - w)) u f := by
  classical
  have : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩ.isBounded.measure_lt_top.ne
  obtain ⟨Du, h⟩ := hu
  obtain ⟨v, hv⟩ := gradient_path hΩ h.spatialWeakGradient
  let y := fun t => if ht : t ∈ Icc 0 T then (h.memLp_slice t ht).toLp (u t) else 0
  have hy (t) (ht : t ∈ Icc 0 T) : u t =ᵐ[volume.restrict Ω] y t := by
    simp only [y, ht, ↓reduceDIte]
    exact (h.memLp_slice t ht).coeFn_toLp.symm
  have hc := (continuous_classes hy).mpr h.continuous_slice
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hval : ∀ᵐ t ∂times T, ‖coord Ω none (v t)‖ ≤ R := by
    filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have e : coord Ω none (v t) = y t := Lp.ext (ht.1.trans (hy _ (Ioo_subset_Icc_self hmem)))
    rw [e]; exact hR _ (Ioo_subset_Icc_self hmem)
  obtain ⟨s, hs⟩ := exists_fifth hΩ hd
  obtain ⟨k, hk⟩ := smooth_energy hΩ.isBounded (contDiff_const (c := (1 : ℝ)))
  obtain ⟨_, -, H⟩ := exists_reaction_product hs (lpNorm_nonneg (f := uncurry a)
    (p := ⊤) (μ := cylinder Ω T))
  obtain ⟨P, hP, H'⟩ := H (times T) (uncurry a) ha.aestronglyMeasurable
    ((ae_le_lpNorm_exponent_top ha).mono fun p hp => by rwa [Real.norm_eq_abs] at hp)
  let w := Lp.const 2 (times T) k - v
  have eb : EnergyBound (coord Ω none) v (max ‖v‖ R) :=
    ⟨le_max_left _ _, hval.mono fun _ ht => ht.trans (le_max_right _ _)⟩
  have ew : EnergyBound (coord Ω none) w (max ‖w‖ (‖coord Ω none k‖ + R)) := by
    refine ⟨le_max_left _ _, ?_⟩
    filter_upwards [hval, Lp.coeFn_sub (Lp.const 2 (times T) k) v,
      Lp.coeFn_const 2 (times T) k] with t ht he hk'
    unfold w
    rw [he, Pi.sub_apply, hk', Function.const_apply, map_sub]
    exact ((norm_sub_le _ _).trans (add_le_add le_rfl ht)).trans (le_max_right _ _)
  obtain ⟨f, hf, -⟩ := H' _ _ _ _ eb ew
  have Hf : Forcing (fun t x w => a t x * w * (1 - w)) u f := by
    refine ⟨by rw [cylinder_eq]; exact h.reaction_integrable, ?_⟩
    filter_upwards [hf, hP, hv, Lp.coeFn_sub (Lp.const 2 (times T) k) v,
      Lp.coeFn_const 2 (times T) k] with t ht hpt hvt he hc'
    intro z
    have hw : w t = k - v t := by unfold w; rw [he, Pi.sub_apply, hc', Function.const_apply]
    rw [ht, hw, hpt, map_sub]
    apply integral_congr_ae
    filter_upwards [hk.2.1, hvt.1, Lp.coeFn_sub (coord Ω none k) (coord Ω none (v t))]
      with x hx hu' he'
    simp only [he', Pi.sub_apply, hx, hu', uncurry, mul_assoc]
  exact ⟨v, f, y, evolution_of_weak hΩ hT hD hA h hv Hf hy h0.coeFn_toLp.symm, hy, Hf⟩

end Domains.Biology.CancerGenomics.FisherKPPWeakEvolution
