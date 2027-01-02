/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Triple
public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Representatives
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Coordinates on paths of injection test triples

Taking a coordinate of a graph path gives an iterated `L²` class. Realize it on the
product cylinder and use Fubini to transfer the norm and the trace estimate.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (surfaceMeasure)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

noncomputable section

variable {n : ℕ} {μ : Measure (E n)} {ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [IsFiniteMeasure ν] in
/-- Two almost everywhere measurable scalar fields on a product of time and finite spatial
measures agree almost everywhere if they agree almost everywhere on almost every slice. -/
public theorem equal_slices {f g : ℝ × E n → ℝ} (hf : AEMeasurable f (ν.prod μ))
    (hg : AEMeasurable g (ν.prod μ)) (he : ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, f (t, y) = g (t, y)) :
    f =ᵐ[ν.prod μ] g := by
  obtain ⟨F, hF, h₁⟩ := hf
  obtain ⟨G, hG, h₂⟩ := hg
  refine h₁.trans (EventuallyEq.trans ?_ h₂.symm)
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hF hG)).2
  filter_upwards [he, Measure.ae_ae_of_ae_prod h₁, Measure.ae_ae_of_ae_prod h₂] with t ht hx hy
  filter_upwards [ht, hx, hy] with y hxy hfy hgy
  exact hfy.symm.trans (hxy.trans hgy)

private theorem lift_coord (q : W →L[ℝ] Lp ℝ 2 μ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∃ Q : Lp W 2 ν →L[ℝ] Lp ℝ 2 (ν.prod μ), ∀ x : Lp W 2 ν,
      (∀ᵐ t ∂ν, ∀ᵐ y ∂μ, Q x (t, y) = q (x t) y) ∧
      ‖Q x‖ ^ 2 = ∫ t, ‖q (x t)‖ ^ 2 ∂ν := by
  choose g hg he using fun x : Lp W 2 ν => realize (q.comp_memLp x)
  let A := fun x => (hg x).toLp _
  have ha (x) : ∀ᵐ t ∂ν, ∀ᵐ y ∂μ, A x (t, y) = q (x t) y := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hg x).coeFn_toLp] with t ht
    filter_upwards [ht, he x t] with y hy hz
    exact hy.trans hz
  let L : Lp W 2 ν →ₗ[ℝ] Lp ℝ 2 (ν.prod μ) :=
    { toFun := A
      map_add' := by
        intro x z
        apply Lp.ext
        apply equal_slices (Lp.aestronglyMeasurable _).aemeasurable
          (Lp.aestronglyMeasurable _).aemeasurable
        filter_upwards [ha (x + z), ha x, ha z, Lp.coeFn_add x z,
          Measure.ae_ae_of_ae_prod (Lp.coeFn_add (A x) (A z))] with t h₁ h₂ h₃ ht h₄
        rw [ht, Pi.add_apply, map_add] at h₁
        filter_upwards [h₁, h₂, h₃, h₄, Lp.coeFn_add (q (x t)) (q (z t))]
          with y hy hx hz he' hq
        simp only [hy, hq, he', Pi.add_apply, hx, hz]
      map_smul' := by
        intro c x
        apply Lp.ext
        apply equal_slices (Lp.aestronglyMeasurable _).aemeasurable
          (Lp.aestronglyMeasurable _).aemeasurable
        filter_upwards [ha (c • x), ha x, Lp.coeFn_smul c x,
          Measure.ae_ae_of_ae_prod (Lp.coeFn_smul c (A x))] with t h₁ h₂ ht h₃
        rw [ht, Pi.smul_apply, map_smul] at h₁
        filter_upwards [h₁, h₂, h₃, Lp.coeFn_smul c (q (x t))] with y hy hx he' hq
        simp only [RingHom.id_apply, hy, hq, he', Pi.smul_apply, hx] }
  have hn (x) : ‖L x‖ ^ 2 = ∫ t, ‖q (x t)‖ ^ 2 ∂ν := by
    change ‖A x‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_prod _ (L2.integrable_inner _ _)]
    apply integral_congr_ae
    filter_upwards [ha x] with t ht
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [hy]
  let T := ContinuousLinearMap.compLpL 2 ν q
  have hb (x) : ‖L x‖ ≤ ‖T‖ * ‖x‖ := by
    refine le_trans ?_ (T.le_opNorm x)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hn, ← real_inner_self_eq_norm_sq, L2.inner_def]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [q.coeFn_compLpL x] with t ht
    simp only [T, ht, real_inner_self_eq_norm_sq]
  exact ⟨L.mkContinuous ‖T‖ hb, fun x => ⟨ha x, hn x⟩⟩

variable {Ω : Set (E n)} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Four copies of the common spatial test space in the Hilbert sum norm. -/
public abbrev Four (V : Type) := PiLp 2 (fun _ : Fin 4 => V)

/-- The volume values of the four components in the Hilbert sum norm. -/
public abbrev Values (Ω : Set (E n)) := PiLp 2 (fun _ : Fin 4 => Lp ℝ 2 (volume.restrict Ω))

private def coords (e : V →ₗᵢ[ℝ] Triple Ω) (i : Fin 4) : Four V →L[ℝ] Triple Ω :=
  e.toContinuousLinearMap.comp (PiLp.proj 2 _ i)

/-- Read the four volume coordinates via an isometric linear embedding into spatial triples. -/
public def project (e : V →ₗᵢ[ℝ] Triple Ω) : Four V →L[ℝ] Values Ω :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (WithLp.fstL 2 ℝ _ _).comp (coords e i))

/-- Component `i` of the value projection is the first coordinate of the `i`th embedded triple. -/
public theorem project_apply (e : V →ₗᵢ[ℝ] Triple Ω) (z : Four V) (i : Fin 4) :
    project e z i = (e (z i)).fst := by rfl

variable [IsFiniteMeasure (volume.restrict Ω)] [IsFiniteMeasure (surfaceMeasure Ω)]

omit [IsFiniteMeasure (volume.restrict Ω)] [IsFiniteMeasure (surfaceMeasure Ω)]
  [IsFiniteMeasure ν] in
private theorem sum_energy (e : V →ₗᵢ[ℝ] Triple Ω) (x : Lp (Four V) 2 ν)
    {a C : ℝ} (ht : ∀ r ∈ Ioc 0 a, ∀ z : V, r * ‖(e z).snd.snd‖ ^ 2 ≤
      C * (‖(e z).fst‖ ^ 2 + r ^ 2 * ∑ i, ‖(e z).snd.fst i‖ ^ 2)) :
    let v := ∑ i, ∫ t, ‖(e (x t i)).fst‖ ^ 2 ∂ν
    let d := ∑ i, ∑ k, ∫ t, ‖(e (x t i)).snd.fst k‖ ^ 2 ∂ν
    let s := ∑ i, ∫ t, ‖(e (x t i)).snd.snd‖ ^ 2 ∂ν
    ‖x‖ ^ 2 = v + d + s ∧ ∀ r ∈ Ioc 0 a, r * s ≤ C * (v + r ^ 2 * d) := by
  let u := fun i (t : ℝ) => ‖(e (x t i)).fst‖ ^ 2
  let d := fun i k (t : ℝ) => ‖(e (x t i)).snd.fst k‖ ^ 2
  let z := fun i (t : ℝ) => ‖(e (x t i)).snd.snd‖ ^ 2
  have hi {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : Four V →L[ℝ] Y) :
      Integrable (fun t => ‖f (x t)‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (f.comp_memLp x).aestronglyMeasurable).mp (f.comp_memLp x)
  have hv (i) : Integrable (u i) ν := hi ((WithLp.fstL 2 ℝ _ _).comp (coords e i))
  have hd (i k) : Integrable (d i k) ν := hi ((PiLp.proj 2 _ k).comp
    ((WithLp.fstL 2 ℝ _ _).comp ((WithLp.sndL 2 ℝ _ _).comp (coords e i))))
  have hs (i) : Integrable (z i) ν := hi ((WithLp.sndL 2 ℝ _ _).comp
    ((WithLp.sndL 2 ℝ _ _).comp (coords e i)))
  have hg (i) := integrable_finsetSum Finset.univ fun k _ => hd i k
  constructor
  · have heq : ‖x‖ ^ 2 = ∫ t, ‖x t‖ ^ 2 ∂ν := by
      exact (real_inner_self_eq_norm_sq x).symm.trans ((L2.inner_def x x).trans
        (integral_congr_ae (.of_forall fun t => real_inner_self_eq_norm_sq (x t))))
    rw [heq, show (fun t => ‖x t‖ ^ 2) = (fun t => ∑ i, ‖x t i‖ ^ 2) from
      funext fun t => PiLp.norm_sq_eq_of_L2 _ (x t)]
    have he (i : Fin 4) (t : ℝ) : ‖x t i‖ ^ 2 = u i t + (∑ k, d i k t) + z i t := by
      rw [← e.norm_map (x t i), WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, add_assoc]
    simp_rw [he]
    have hj (i) : Integrable (fun t => u i t + (∑ k, d i k t) + z i t) ν :=
      ((hv i).add (hg i)).add (hs i)
    rw [integral_finsetSum _ (fun i _ => hj i)]
    have hj' (i) : Integrable (fun t => u i t + ∑ k, d i k t) ν := (hv i).add (hg i)
    simp_rw [fun i => integral_add (hj' i) (hs i),
      fun i => integral_add (hv i) (hg i),
      fun i => integral_finsetSum Finset.univ (fun k _ => hd i k), Finset.sum_add_distrib]
    rfl
  · intro r hr
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hle := integral_mono ((hs i).const_mul r)
      (((hv i).add ((hg i).const_mul (r ^ 2))).const_mul C)
      (fun t => ht r hr (x t i))
    simp only [Pi.add_apply] at hle
    rw [integral_const_mul, integral_const_mul, integral_add (hv i) ((hg i).const_mul _),
      integral_const_mul, integral_finsetSum _ (fun k _ => hd i k)] at hle
    simpa only [Finset.mul_sum] using hle

set_option maxHeartbeats 800000 in
-- Each coordinate map carries the nested product norm and both measure restrictions.
/-- For finite time, volume and surface measures, a trace estimate on the isometric image
of a real Hilbert space `V` holds also on paths in four copies of `V`. The coordinate
maps into product `L²` agree with the prescribed classes on almost all time slices and their
squared norms sum to the squared path norm. -/
public theorem path_maps (e : V →ₗᵢ[ℝ] Triple Ω) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {a C : ℝ} (ht : ∀ r ∈ Ioc 0 a, ∀ z : V, r * ‖(e z).snd.snd‖ ^ 2 ≤
      C * (‖(e z).fst‖ ^ 2 + r ^ 2 * ∑ i, ‖(e z).snd.fst i‖ ^ 2)) :
    ∃ (U : Fin 4 → Lp (Four V) 2 ν →L[ℝ] Lp ℝ 2 (ν.prod (volume.restrict Ω)))
      (D : Fin 4 → Fin n → Lp (Four V) 2 ν →L[ℝ] Lp ℝ 2 (ν.prod (volume.restrict Ω)))
      (Z : Fin 4 → Lp (Four V) 2 ν →L[ℝ] Lp ℝ 2 (ν.prod (surfaceMeasure Ω))),
      (∀ x i, ∀ᵐ t ∂ν, ∀ᵐ y ∂volume.restrict Ω, U i x (t, y) = (e (x t i)).fst y) ∧
      (∀ x i k, ∀ᵐ t ∂ν, ∀ᵐ y ∂volume.restrict Ω, D i k x (t, y) = (e (x t i)).snd.fst k y) ∧
      (∀ x i, ∀ᵐ t ∂ν, ∀ᵐ y ∂surfaceMeasure Ω, Z i x (t, y) = (e (x t i)).snd.snd y) ∧
      (∀ x, ‖x‖ ^ 2 = (∑ i, ‖U i x‖ ^ 2) + (∑ i, ∑ k, ‖D i k x‖ ^ 2) + ∑ i, ‖Z i x‖ ^ 2) ∧
      ∀ x r, r ∈ Ioc 0 a → r * (∑ i, ‖Z i x‖ ^ 2) ≤ C *
        ((∑ i, ‖U i x‖ ^ 2) + r ^ 2 * ∑ i, ∑ k, ‖D i k x‖ ^ 2) := by
  let u : Fin 4 → Four V →L[ℝ] Lp ℝ 2 (volume.restrict Ω) :=
    fun i => (WithLp.fstL 2 ℝ _ _).comp (coords e i)
  let w := fun i => (WithLp.sndL 2 ℝ _ _).comp (coords e i)
  let d := fun i (k : Fin n) => (PiLp.proj 2 _ k).comp ((WithLp.fstL 2 ℝ _ _).comp (w i))
  let z := fun i => (WithLp.sndL 2 ℝ _ _).comp (w i)
  choose U hU using fun i => lift_coord (u i) ν
  choose D hD using fun i k => lift_coord (d i k) ν
  choose Z hZ using fun i => lift_coord (z i) ν
  refine ⟨U, D, Z, fun x i => (hU i x).1, fun x i k => (hD i k x).1,
    fun x i => (hZ i x).1, ?_, ?_⟩
  · intro x
    simp_rw [(fun i => (hU i x).2), (fun i k => (hD i k x).2), (fun i => (hZ i x).2)]
    exact (sum_energy e x ht).1
  · intro x r hr
    simp_rw [(fun i => (hU i x).2), (fun i k => (hD i k x).2), (fun i => (hZ i x).2)]
    exact (sum_energy e x ht).2 r hr

end

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
