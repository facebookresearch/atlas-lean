/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.State
public import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.Unscale
import Domains.Biology.CancerGenomics.BoundaryInjectionLinearization.PathEquation
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Four equations on the injection cylinder

Realize the graph solution and test in one component at a time. This yields the
weak equation for each field and a common trace for the boundary feedback.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder (IsSmoothBoundedDomain)
open Domains.Biology.CancerGenomics.ElasticPhaseFieldTumourControl
  (cylMeasure lateralMeasure surfaceMeasure IsH1 IsTrace IsL2H1Trace)

namespace Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization

noncomputable section

variable {n : ℕ} {Ω : Set (E n)} {T : ℝ} {V : Type} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [CompleteSpace V]

local notation "τ" => volume.restrict (Ioo 0 T)
local notation "μ" => volume.restrict Ω
local notation "σ" => surfaceMeasure Ω
local notation "Qm" => Measure.prod τ μ
local notation "Sm" => Measure.prod τ σ
local notation "Vec" => Fin 4 → ℝ

private theorem reaction_sum (F : Vec →L[ℝ] Vec) (w : Vec) (i : Fin 4) :
    F w i = ∑ j, F (Pi.single j 1) i * w j := by
  have h : (∑ j, w j • (Pi.single j 1 : Vec)) = w := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using Finset.univ_sum_single w
  calc
    _ = F (∑ j, w j • (Pi.single j 1 : Vec)) i := by rw [h]
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]

omit [CompleteSpace V] in
private theorem single_test (i : Fin 4) (x : V) {z : Lp (Four V) 2 τ}
    {f : ℝ → ℝ} (hz : ∀ᵐ t ∂τ, z t = f t • PiLp.single 2 i x) :
    (∀ᵐ t ∂τ, z t i = f t • x) ∧ (∀ᵐ t ∂τ, ∀ j, j ≠ i → z t j = 0) := by
  constructor
  · filter_upwards [hz] with t ht
    rw [ht, PiLp.smul_apply, PiLp.single_apply, ite_eq_left rfl]
  · filter_upwards [hz] with t ht j hj
    rw [ht, PiLp.smul_apply, PiLp.single_apply, ite_eq_right hj, smul_zero]

private theorem test_field {m : Measure (E n)} [IsFiniteMeasure m] {f : ℝ → ℝ}
    (hf : Continuous f) {ζ : E n → ℝ} {w : Lp ℝ 2 m} (hw : ⇑w =ᵐ[m] ζ)
    {z : Lp ℝ 2 (Measure.prod τ m)}
    (he : ∀ᵐ t ∂τ, ∀ᵐ y ∂m, z (t, y) = (f t • w : Lp ℝ 2 m) y) :
    ∀ᵐ p ∂Measure.prod τ m, z p = f p.1 * ζ p.2 := by
  have hm := ((Lp.memLp w).ae_eq hw).aestronglyMeasurable.aemeasurable
  refine equal_slices (Lp.aestronglyMeasurable z).aemeasurable
    (hf.aemeasurable.comp_fst.mul hm.comp_snd) ?_
  filter_upwards [he] with t ht
  filter_upwards [ht, hw, Lp.coeFn_smul (f t) w] with y hy hy' hy''
  rw [hy, hy'', Pi.smul_apply, hy', smul_eq_mul]

set_option maxHeartbeats 900000 in
-- Testing here links all four sets of graph coordinates and both cylinders.
private theorem from_graph [IsFiniteMeasure (volume.restrict Ω)]
    [IsFiniteMeasure (surfaceMeasure Ω)] (e : V →ₗᵢ[ℝ] Triple Ω)
    (he : ∀ z : V, ∀ v d γ, ⇑(e z).fst =ᵐ[μ] v → (∀ k, ⇑((e z).snd.fst k) =ᵐ[μ] d k) →
      ⇑(e z).snd.snd =ᵐ[σ] γ → IsH1 Ω v d ∧ IsTrace Ω v d γ)
    (htest : ∀ v d γ, IsH1 Ω v d → IsTrace Ω v d γ → ∃ z : V,
      ⇑(e z).fst =ᵐ[μ] v ∧ (∀ k, ⇑((e z).snd.fst k) =ᵐ[μ] d k) ∧ ⇑(e z).snd.snd =ᵐ[σ] γ)
    {a C δ : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ)
    (ht : ∀ r ∈ Ioc 0 a, ∀ z : V, r * ‖(e z).snd.snd‖ ^ 2 ≤
      C * (‖(e z).fst‖ ^ 2 + r ^ 2 * ∑ i, ‖(e z).snd.fst i‖ ^ 2))
    (A : Fin 4 → ℝ × E n → ℝ) (R : ℝ × E n → Vec →L[ℝ] Vec) (b g : ℝ × E n → ℝ)
    (hA : ∀ i, MemLp (A i) ⊤ Qm ∧ ∀ᵐ z ∂Qm, δ ≤ A i z)
    (hR : ∀ i j, MemLp (fun z => R z (Pi.single j 1) i) ⊤ Qm)
    (hb : MemLp b ⊤ Sm) (hg : MemLp g ⊤ Sm) :
    ∃ (Y : Fin 4 → ℝ → E n → ℝ) (d : Fin 4 → Fin n → ℝ → E n → ℝ) (s : ℝ → E n → ℝ),
      IsL2H1Trace T Ω (Y 0) (d 0) s ∧ ∀ i, IsWeakEquation T Ω (fun t x => A i (t, x))
        (Y i) (d i) (fun _ => 0) (fun t x => R (t, x) (fun j => Y j t x) i)
        (fun t x => if i = 3 then g (t, x) + b (t, x) * s t x else 0) := by
  obtain ⟨U, D, Z, hU, hD, hZ, hn, htr⟩ := path_maps e (volume.restrict (Ioo 0 T)) ht
  let M := fun i => weight (hA i).1
  let N := fun i j => weight (hR i j)
  obtain ⟨l, u, p, G, hp, hp₀, hp', hG, h⟩ := path_solution e U D Z M N (weight hb) g
    (hg.mono_exponent le_top) ha hC hδ (fun i => weight_lower (hA i).1 (hA i).2) hU hD hZ hn htr
  have hc (i : Fin 4) : Continuous fun t => p t i := (PiLp.continuous_apply _ _ i).comp hp
  have hpz (i : Fin 4) : p 0 i = 0 := by rw [hp₀]; rfl
  have hpi (i : Fin 4) : ∀ᵐ t ∂τ, p t i = (e (u t i)).fst := by
    filter_upwards [hp'] with t ht'
    rw [ht', project_apply]
  choose Y d s hs using fun i => component e he l (fun t => u t i) (fun t => p t i)
    (hc i) (hpz i) (hpi i) (U i u) (fun k => D i k u) (Z i u) (hU u i) (hD u i) (hZ u i)
  refine ⟨Y, d, s 0, (hs 0).1, fun i => ?_⟩
  obtain ⟨hY, hcont, h₀, hy, hd, _⟩ := hs i
  refine ⟨hY.1, hcont, h₀, ?_⟩
  intro θ hθ ζ dζ γ hζ hγ
  obtain ⟨v, hv, hdv, hgv⟩ := htest ζ dζ γ hζ hγ
  obtain ⟨z, w, hz, hw, hwz⟩ := test_pair (PiLp.single 2 i v : Four V) hθ l
  obtain ⟨hz₁, hz₂⟩ := single_test i v hz
  obtain ⟨hw₁, hw₂⟩ := single_test i v hw
  obtain ⟨hφ, hψ, -⟩ := weighted_test hθ l
  have hq : cylMeasure T Ω = Qm := by
    rw [cylMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hq]
  refine unscale l θ ζ dζ γ (fun t x => A i (t, x)) (Y i) (d i)
    (fun t x => R (t, x) (fun j => Y j t x) i)
    (fun t x => if i = 3 then g (t, x) + b (t, x) * s 0 t x else 0)
    (U i u) (∑ j, N i j (U j u)) (U i z) (U i w)
    (if i = 3 then G + weight hb (Z 0 u) else 0) (Z i w) (fun k => M i (D i k u))
    (fun k => D i k w) hy ?_ ?_ ?_ ?_ ?_ ?_ ?_ (h i z w hwz hz₂ hw₂)
  · intro k
    filter_upwards [hd k, weight_ae (hA i).1 (D i k u)] with r hr hr'
    unfold M
    rw [hr, hr']; ring
  · have hcols := ae_all_iff.mpr fun j => weight_ae (hR i j) (U j u)
    have hvals := ae_all_iff.mpr fun j => (hs j).2.2.2.1
    filter_upwards [hcols, hvals, Lp.coeFn_fun_finsetSum Finset.univ (fun j => N i j (U j u))]
      with r hr hr' hsum
    rw [reaction_sum, hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold N
    rw [hr' j, hr j]; ring
  · filter_upwards [hG, (hs 0).2.2.2.2.2, Lp.coeFn_add G (weight hb (Z 0 u)),
      weight_ae hb (Z 0 u), Lp.coeFn_zero ℝ 2 (Measure.prod τ σ)] with r hr hr' he' hw' hzero
    fin_cases i
    all_goals
      first
      | change 0 = _ * (0 : Lp ℝ 2 Sm) r
        rw [hzero, Pi.zero_apply, mul_zero]
      | change g r + b r * s 0 r.1 r.2 = Real.exp (l * r.1) * (G + weight hb (Z 0 u)) r
        rw [he', Pi.add_apply, hr, hr', hw', mul_add, ← mul_assoc (Real.exp _),
          ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        ring
  · apply test_field hψ hv
    filter_upwards [hz₁, hU z i] with t ht' hu
    rw [ht', map_smul, WithLp.smul_fst] at hu
    exact hu
  · apply test_field hφ hv
    filter_upwards [hw₁, hU w i] with t ht' hu
    rw [ht', map_smul, WithLp.smul_fst] at hu
    exact hu
  · apply test_field hφ hgv
    filter_upwards [hw₁, hZ w i] with t ht' hu
    rw [ht', map_smul, WithLp.smul_snd, WithLp.smul_snd] at hu
    exact hu
  · intro k
    apply test_field hφ (hdv k)
    filter_upwards [hw₁, hD w i k] with t ht' hu
    rw [ht', map_smul, WithLp.smul_snd, WithLp.smul_fst, PiLp.smul_apply] at hu
    exact hu

private theorem use_closed_graph {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (W : Submodule ℝ Y) (hc : IsClosed (W : Set Y)) {P : Prop}
    (h : ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (e : X →ₗᵢ[ℝ] Y), (∀ x, e x ∈ W) → (∀ y ∈ W, ∃ x, e x = y) → P) : P := by
  have : CompleteSpace W := hc.completeSpace_coe
  exact h W W.subtypeₗᵢ (fun x => x.property) (fun y hy => ⟨⟨y, hy⟩, rfl⟩)

/-- On a smooth bounded domain, suppose all four scalar diffusion coefficients are essentially
bounded with a common positive lower bound almost everywhere on the volume cylinder and all
entries of a linear reaction matrix are essentially bounded there. For essentially bounded
lateral load `g` and feedback coefficient `b`, there are four weak solutions with zero initial
data, reactions obtained by applying the matrix to the four values, and a lateral trace `s`
of component zero. The boundary flux is `g + b s` for component three and zero otherwise. -/
public theorem four_equations (h : IsSmoothBoundedDomain Ω) {δ : ℝ} (hδ : 0 < δ)
    (A : Fin 4 → ℝ × E n → ℝ) (R : ℝ × E n → Vec →L[ℝ] Vec) (b g : ℝ × E n → ℝ)
    (hA : ∀ i, MemLp (A i) ⊤ (cylMeasure T Ω) ∧ ∀ᵐ z ∂cylMeasure T Ω, δ ≤ A i z)
    (hR : ∀ i j, MemLp (fun z => R z (Pi.single j 1) i) ⊤ (cylMeasure T Ω))
    (hb : MemLp b ⊤ (lateralMeasure T Ω)) (hg : MemLp g ⊤ (lateralMeasure T Ω)) :
    ∃ (Y : Fin 4 → ℝ → E n → ℝ) (d : Fin 4 → Fin n → ℝ → E n → ℝ) (s : ℝ → E n → ℝ),
      IsL2H1Trace T Ω (Y 0) (d 0) s ∧ ∀ i, IsWeakEquation T Ω (fun t x => A i (t, x))
        (Y i) (d i) (fun _ => 0) (fun t x => R (t, x) (fun j => Y j t x) i)
        (fun t x => if i = 3 then g (t, x) + b (t, x) * s t x else 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact h.isBounded.measure_lt_top⟩
  have : IsFiniteMeasure (surfaceMeasure Ω) := (surface_bound h).1
  obtain ⟨W, hc, hw, a, C, ha, hC, ht⟩ := spatial_graph h
  apply use_closed_graph W hc
  intro X _ _ _ e hem hes
  have hq : cylMeasure T Ω = Qm := by
    rw [cylMeasure, Measure.prod_restrict, Measure.volume_eq_prod]
  rw [hq] at hA hR
  refine from_graph e ?_ ?_ ha hC hδ (fun r hr z => ht r hr (e z) (hem z)) A R b g hA hR hb hg
  · exact fun z v d γ hv hd hs => (hw (e z) v d γ hv hd hs).mp (hem z)
  · intro v d γ hv hs
    let z : Triple Ω := WithLp.toLp 2 (hv.1.toLp v, WithLp.toLp 2
      (WithLp.toLp 2 fun k => (hv.2 k).1.toLp (d k), hs.1.toLp γ))
    have hz : z ∈ W := (hw z v d γ hv.1.coeFn_toLp (fun k => (hv.2 k).1.coeFn_toLp)
      hs.1.coeFn_toLp).mpr ⟨hv, hs⟩
    obtain ⟨x, hx⟩ := hes z hz
    refine ⟨x, ?_⟩
    rw [hx]
    exact ⟨hv.1.coeFn_toLp, fun k => (hv.2 k).1.coeFn_toLp, hs.1.coeFn_toLp⟩

end

end Domains.Biology.CancerGenomics.BoundaryDrugInjection.Linearization
