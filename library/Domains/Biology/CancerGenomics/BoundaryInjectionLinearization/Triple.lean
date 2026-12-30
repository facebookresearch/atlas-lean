/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.TraceEstimate
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Tactic.Linarith

/-!
# The graph of spatial tests with boundary values

As in `MathlibExt.Analysis.PDE.PoissonDirichlet`, close the graph of the gradient in a
Hilbert product. Here the approximants have ambient support and we retain the boundary
component as well. The resulting subspace describes exactly the tests allowed in the
injection equations.
-/

open MeasureTheory Set Filter Topology
open scoped Distributions ContDiff RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl (surfaceMeasure IsH1 IsTrace)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

noncomputable section

variable {n : ℕ} {Ω : Set (E n)}

/-- The Hilbert product of a volume value, its `n` prospective partial derivatives,
and a boundary value. Membership in the product alone imposes no compatibility. -/
public abbrev Triple (Ω : Set (E n)) := WithLp 2 (Lp ℝ 2 (volume.restrict Ω) ×
  WithLp 2 (PiLp 2 (fun _ : Fin n => Lp ℝ 2 (volume.restrict Ω)) × Lp ℝ 2 (surfaceMeasure Ω)))

private abbrev Smooth (n : ℕ) := 𝓓((⊤ : TopologicalSpace.Opens (E n)), ℝ)

private def der (i : Fin n) : Smooth n →L[ℝ] Smooth n :=
  TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i 1)

private theorem der_eq (i : Fin n) (w : Smooth n) : ⇑(der i w) = partialDeriv i w := by
  rfl

private def restrictL (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] :
    Smooth n →ₗ[ℝ] Lp ℝ 2 μ where
  toFun w := (w.continuous.memLp_of_hasCompactSupport w.hasCompactSupport).toLp w
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c _ := MemLp.toLp_const_smul c _

private theorem restrict_ae (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] (w : Smooth n) :
    ⇑(restrictL μ w) =ᵐ[μ] w :=
  (w.continuous.memLp_of_hasCompactSupport (p := 2) w.hasCompactSupport).coeFn_toLp

variable [IsFiniteMeasure (surfaceMeasure Ω)]

private def embed (Ω : Set (E n)) [IsFiniteMeasure (surfaceMeasure Ω)] :
    Smooth n →ₗ[ℝ] Triple Ω where
  toFun w := WithLp.toLp 2 (restrictL (volume.restrict Ω) w,
    WithLp.toLp 2 (WithLp.toLp 2 (fun i => restrictL (volume.restrict Ω) (der i w)),
      restrictL (surfaceMeasure Ω) w))
  map_add' w z := by
    simp only [map_add]
    rfl
  map_smul' c w := by
    simp only [map_smul, RingHom.id_apply]
    rfl

/-- `Lp.tendsto_Lp_iff_tendsto_eLpNorm'` for smooth restrictions and a chosen representative. -/
private theorem coord_limit {μ : Measure (E n)} [IsLocallyFiniteMeasure μ]
    (u : ℕ → Smooth n) {z : Lp ℝ 2 μ} {f : E n → ℝ} (he : ⇑z =ᵐ[μ] f) :
    Tendsto (fun k => restrictL μ (u k)) atTop (𝓝 z) ↔
      Tendsto (fun k => eLpNorm (⇑(u k) - f) 2 μ) atTop (𝓝 0) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
  exact tendsto_congr' (.of_forall fun k => eLpNorm_congr_ae ((restrict_ae μ (u k)).sub he))

omit [IsFiniteMeasure (surfaceMeasure Ω)] in
private theorem components {z : Triple Ω} {u : ℕ → Triple Ω} :
    Tendsto u atTop (𝓝 z) ↔ Tendsto (fun k => (u k).fst) atTop (𝓝 z.fst) ∧
      (∀ i, Tendsto (fun k => (u k).snd.fst i) atTop (𝓝 (z.snd.fst i))) ∧
      Tendsto (fun k => (u k).snd.snd) atTop (𝓝 z.snd.snd) := by
  constructor
  · intro h
    have hs := ((WithLp.continuous_snd _ _ _).tendsto _).comp h
    exact ⟨((WithLp.continuous_fst _ _ _).tendsto _).comp h,
      fun i => ((PiLp.continuous_apply _ _ i).tendsto _).comp
        (((WithLp.continuous_fst _ _ _).tendsto _).comp hs),
      ((WithLp.continuous_snd _ _ _).tendsto _).comp hs⟩
  · rintro ⟨hv, hd, hg⟩
    have hd' : Tendsto (fun k => (u k).snd.fst.ofLp) atTop (𝓝 z.snd.fst.ofLp) :=
      tendsto_pi_nhds.mpr hd
    have hπ := ((PiLp.continuous_toLp 2 _).tendsto _).comp hd'
    have hs := ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hπ.prodMk_nhds hg)
    exact ((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp (hv.prodMk_nhds hs)

private theorem approx_iff {z : Triple Ω} {w : ℕ → Smooth n}
    {v γ : E n → ℝ} {d : Fin n → E n → ℝ}
    (hv : ⇑z.fst =ᵐ[volume.restrict Ω] v) (hd : ∀ i, ⇑(z.snd.fst i) =ᵐ[volume.restrict Ω] d i)
    (hg : ⇑z.snd.snd =ᵐ[surfaceMeasure Ω] γ) :
    Tendsto (fun k => embed Ω (w k)) atTop (𝓝 z) ↔
      Tendsto (fun k => eLpNorm (⇑(w k) - v) 2 (volume.restrict Ω)) atTop (𝓝 0) ∧
      (∀ i, Tendsto (fun k => eLpNorm (partialDeriv i (w k) - d i) 2 (volume.restrict Ω))
        atTop (𝓝 0)) ∧
      Tendsto (fun k => eLpNorm (⇑(w k) - γ) 2 (surfaceMeasure Ω)) atTop (𝓝 0) := by
  rw [components]
  refine and_congr (coord_limit w hv) (and_congr (forall_congr' fun i => ?_) (coord_limit w hg))
  have h := coord_limit (fun k => der i (w k)) (hd i)
  simp only [der_eq] at h
  exact h

private theorem pairing {μ : Measure (E n)} {a b : Lp ℝ 2 μ} {f g : E n → ℝ}
    (ha : ⇑a =ᵐ[μ] f) (hb : ⇑b =ᵐ[μ] g) : ⟪a, b⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with x hx hy
  simp [hx, hy, mul_comm]

private theorem weak_of_graph {z : Triple Ω} (hz : z ∈ (embed Ω).range.topologicalClosure)
    {v : E n → ℝ} {d : Fin n → E n → ℝ}
    (hv : ⇑z.fst =ᵐ[volume.restrict Ω] v) (hd : ∀ i, ⇑(z.snd.fst i) =ᵐ[volume.restrict Ω] d i) :
    IsH1 Ω v d := by
  refine ⟨(Lp.memLp _).ae_eq hv, fun i => ⟨(Lp.memLp _).ae_eq (hd i), ?_⟩⟩
  intro φ hφ
  let ψ : Smooth n := ⟨φ, hφ.1, hφ.2.1, subset_univ _⟩
  let L := restrictL (volume.restrict Ω)
  have hdψ : ⇑(L (der i ψ)) =ᵐ[volume.restrict Ω] partialDeriv i φ :=
    (restrict_ae _ _).trans (EventuallyEq.of_eq (der_eq i ψ))
  have hψ : ⇑(L ψ) =ᵐ[volume.restrict Ω] φ := restrict_ae _ ψ
  rw [← pairing hv hdψ, ← pairing (hd i) hψ]
  let s := {q : Triple Ω | ⟪q.fst, L (der i ψ)⟫ = -⟪q.snd.fst i, L ψ⟫}
  have hclosed : IsClosed s := isClosed_eq (by fun_prop) (by fun_prop)
  refine (show z ∈ s from (closure_minimal ?_ hclosed) hz)
  rintro _ ⟨w, rfl⟩
  change ⟪L w, L (der i ψ)⟫ = -⟪L (der i w), L ψ⟫
  have hdw : ⇑(L (der i w)) =ᵐ[volume.restrict Ω] partialDeriv i w :=
    (restrict_ae _ _).trans (EventuallyEq.of_eq (der_eq i w))
  rw [pairing (restrict_ae _ w) hdψ, pairing hdw hψ]
  have h1 : (∫ x in Ω, w x * partialDeriv i φ x) = ∫ x, w x * partialDeriv i φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [partialDeriv, fderiv_of_notMem_tsupport ℝ (fun h => hx (hφ.2.2 h))]
    simp
  have h2 : (∫ x in Ω, partialDeriv i w x * φ x) = ∫ x, partialDeriv i w x * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]
  change _ = -∫ x in Ω, partialDeriv i w x * φ x
  rw [h1, h2]
  have hc (u : Smooth n) : Continuous (partialDeriv i u) := (der_eq i u) ▸ (der i u).continuous
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (((hc w).mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((w.continuous.mul (hc ψ)).integrable_of_hasCompactSupport w.hasCompactSupport.mul_right)
    ((w.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport
      w.hasCompactSupport.mul_right)
    (fun x _ => (w.contDiff.differentiable (by simp)) x)
    (fun x _ => (hφ.1.differentiable (by simp)) x)

private theorem graph_bound (h : IsSmoothBoundedDomain Ω) :
    ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ r ∈ Ioc 0 a,
      ∀ z ∈ (embed Ω).range.topologicalClosure, r * ‖z.snd.snd‖ ^ 2 ≤
        C * (‖z.fst‖ ^ 2 + r ^ 2 * ∑ i, ‖z.snd.fst i‖ ^ 2) := by
  obtain ⟨a, C, ha, hC, hb⟩ := trace_bound h
  refine ⟨a, C, ha, hC, fun r hr => ?_⟩
  let s := {q : Triple Ω | r * ‖q.snd.snd‖ ^ 2 ≤
    C * (‖q.fst‖ ^ 2 + r ^ 2 * ∑ i, ‖q.snd.fst i‖ ^ 2)}
  have hclosed : IsClosed s := isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal (t := s) _ hclosed
  rintro _ ⟨w, rfl⟩
  have hsq (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] (u : Smooth n) :
      ‖restrictL μ u‖ ^ 2 = ∫ x, u x ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, pairing (restrict_ae μ u) (restrict_ae μ u)]
    simp only [sq]
  have hh := hb r hr w w.contDiff
  rw [integral_finsetSum] at hh
  · simpa only [s, mem_ofPred_eq, embed, LinearMap.coe_mk, AddHom.coe_mk, WithLp.toLp_fst,
      WithLp.toLp_snd, WithLp.ofLp_toLp, hsq, der_eq] using hh
  · intro i _
    rw [← der_eq]
    have hm := (der i w).continuous.memLp_of_hasCompactSupport (p := 2)
      (μ := volume.restrict Ω) (der i w).hasCompactSupport
    exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm

/-- On a smooth bounded domain with finite surface measure, a closed linear subspace of
triples describes exactly the `IsH1` and `IsTrace` conditions on arbitrary representatives.
The adjustable boundary estimate holds on the entire subspace for all sufficiently small
positive radii. -/
public theorem spatial_graph (h : IsSmoothBoundedDomain Ω) :
    ∃ V : Submodule ℝ (Triple Ω), IsClosed (V : Set (Triple Ω)) ∧
      (∀ (z : Triple Ω) (v : E n → ℝ) (d : Fin n → E n → ℝ) (γ : E n → ℝ),
        ⇑z.fst =ᵐ[volume.restrict Ω] v → (∀ i, ⇑(z.snd.fst i) =ᵐ[volume.restrict Ω] d i) →
        ⇑z.snd.snd =ᵐ[surfaceMeasure Ω] γ → (z ∈ V ↔ IsH1 Ω v d ∧ IsTrace Ω v d γ)) ∧
      ∃ a C : ℝ, 0 < a ∧ 0 ≤ C ∧ ∀ r ∈ Ioc 0 a, ∀ z ∈ V,
        r * ‖z.snd.snd‖ ^ 2 ≤ C * (‖z.fst‖ ^ 2 + r ^ 2 * ∑ i, ‖z.snd.fst i‖ ^ 2) := by
  refine ⟨(embed Ω).range.topologicalClosure, (embed Ω).range.isClosed_topologicalClosure,
    ?_, graph_bound h⟩
  intro z v d γ hv hd hg
  constructor
  · intro hz
    refine ⟨weak_of_graph hz hv hd, (Lp.memLp _).ae_eq hg, ?_⟩
    obtain ⟨u, hu, hl⟩ := mem_closure_iff_seq_limit.mp hz
    choose w hw using hu
    refine ⟨fun k => w k, fun k => ⟨(w k).contDiff, (w k).hasCompactSupport⟩,
      (approx_iff (w := w) hv hd hg).mp ?_⟩
    exact hl.congr' (.of_forall fun k => (hw k).symm)
  · rintro ⟨_, _, w, hw, hw'⟩
    let u : ℕ → Smooth n := fun k => ⟨w k, (hw k).1, (hw k).2, subset_univ _⟩
    exact mem_closure_iff_seq_limit.mpr ⟨_, fun k => ⟨u k, rfl⟩,
      (approx_iff (w := u) hv hd hg).mpr hw'⟩

end

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
