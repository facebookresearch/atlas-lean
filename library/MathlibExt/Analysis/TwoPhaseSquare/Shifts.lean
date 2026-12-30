/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Graph
public import Mathlib.MeasureTheory.Function.Holder
import MathlibExt.Analysis.TwoPhaseSquare.Compact
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-!
# Shifted tests in the Dirichlet graph

The cutoff of a translated difference belongs to the Dirichlet graph wherever the cutoff
is supported. Shift it back in the weak equation to test against differences of the flux.
-/

open MeasureTheory Set Filter Topology Function InnerProductSpace
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)

variable {Ω U : Set E} {u : H} {g : V} {η : E → ℝ} {h : E}

section
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Translation `x ↦ x + h` acting by precomposition on global `L²` classes in the plane. -/
@[expose] public def shift (h : E) :
    Lp Y 2 (volume : Measure E) →ₗᵢ[ℝ] Lp Y 2 (volume : Measure E) :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume h)

/-- Translation agrees almost everywhere with pointwise precomposition. -/
public lemma shift_ae (h : E) (f : Lp Y 2 (volume : Measure E)) :
    shift h f =ᵐ[volume] fun x => f (x + h) := Lp.coeFn_compMeasurePreserving f _

private lemma inner_shift (h : E) (f k : Lp Y 2 (volume : Measure E)) :
    ⟪shift h f, k⟫ = ⟪f, shift (-h) k⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_add_right_eq_self
    (fun x => ⟪f x, shift (-h) k x⟫) h]
  apply integral_congr_ae
  filter_upwards [shift_ae h f, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae
    (shift_ae (-h) k)] with x hx hy
  simp [hx, hy]

end

private lemma shift_test (hp : (u, g) ∈ testPairs Ω) (h : E) :
    (shift h u, shift h g) ∈ testPairs ((fun x => x + h) ⁻¹' Ω) := by
  obtain ⟨v, hv, eu, eg⟩ := hp
  let τ := Homeomorph.addRight h
  have hτ : ContDiff ℝ ∞ (⇑τ) := contDiff_id.add contDiff_const
  refine ⟨v ∘ τ, ⟨hv.1.comp hτ, hv.2.1.comp_homeomorph τ, ?_⟩, ?_, ?_⟩
  · rw [tsupport_comp_eq_preimage]
    exact preimage_mono hv.2.2
  · exact (shift_ae h u).trans
      ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp eu)
  · refine (shift_ae h g).trans
      (((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp eg).trans ?_)
    refine Eventually.of_forall fun x => (toDual ℝ E).injective ?_
    have hd : HasFDerivAt (⇑τ) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).add_const h
    change toDual ℝ E (gradient v (τ x)) = toDual ℝ E (gradient (v ∘ τ) x)
    rw [toDual_gradient, toDual_gradient,
      (((hv.1.differentiable (by simp)) (τ x)).hasFDerivAt.comp x hd).fderiv,
      ContinuousLinearMap.comp_id]

private lemma dirichlet_mono (hs : Ω ⊆ U) : dirichlet Ω ≤ dirichlet U := by
  apply Submodule.topologicalClosure_mono
  rintro p ⟨v, hv, ev, eg⟩
  exact ⟨v, ⟨hv.1, hv.2.1, hv.2.2.trans hs⟩, ev, eg⟩

/-- A Dirichlet pair on a planar set satisfies the `L²` translation bound with constant the
`L²` norm of its gradient. -/
public lemma shift_value (hp : (u, g) ∈ dirichlet Ω) (h : E) :
    ‖shift h u - u‖ ^ 2 ≤ ‖h‖ ^ 2 * ‖g‖ ^ 2 := by
  obtain ⟨f, G, hw, hu, hg⟩ := test_approx hp
  refine le_of_tendsto_of_tendsto'
    (((((shift h).continuous.tendsto _).comp hu).sub hu).norm.pow 2)
    ((hg.norm.pow 2).const_mul _) ?_
  intro i
  obtain ⟨v, hv, ev, eg⟩ := hw i
  have eh : shift h (f i) - f i =ᵐ[volume] fun x => v (x + h) - v x :=
    (Lp.coeFn_sub _ _).trans (((shift_ae h (f i)).trans
      ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp ev)).sub ev)
  change ‖shift h (f i) - f i‖ ^ 2 ≤ ‖h‖ ^ 2 * ‖G i‖ ^ 2
  rw [mass_eq eh, gradient_energy (g := G i) (v := v) eg]
  exact translation_sq hv.1 hv.2.1 h

private lemma shift_graph (hp : (u, g) ∈ dirichlet Ω) (h : E)
    (hs : (fun x => x + h) ⁻¹' Ω ⊆ U) : (shift h u, shift h g) ∈ dirichlet U := by
  obtain ⟨f, G, hw, hu, hg⟩ := test_approx hp
  apply dirichlet_mono hs
  exact (testPairs _).isClosed_topologicalClosure.mem_of_tendsto
    ((((shift h).continuous.tendsto _).comp hu).prodMk_nhds
      (((shift h).continuous.tendsto _).comp hg))
    (Eventually.of_forall fun n => (testPairs _).le_topologicalClosure (shift_test (hw n) h))

private lemma cut_graph (hp : (u, g) ∈ dirichlet univ) (hη : IsTestFunctionOn U η) :
    ∃ (w : H) (k : V), (w, k) ∈ dirichlet U ∧
      ∀ᵐ x ∂volume, w x = η x * u x ∧ k x = η x • g x + u x • gradient η x := by
  have ht : MemLp η ∞ := hη.1.continuous.memLp_of_hasCompactSupport hη.2.1
  have hc : Continuous (gradient η) :=
    (toDual ℝ E).symm.continuous.comp (hη.1.continuous_fderiv (by simp))
  have hd : MemLp (gradient η) ∞ := hc.memLp_of_hasCompactSupport
    ((hη.2.1.fderiv ℝ).comp_left (g := (toDual ℝ E).symm) (map_zero _))
  let R : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let P : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let L : H →L[ℝ] H := R.holderL volume ∞ 2 2 (ht.toLp η)
  let M : V →L[ℝ] V := P.holderL volume ∞ 2 2 (ht.toLp η)
  let N : H →L[ℝ] V := P.flip.holderL volume ∞ 2 2 (hd.toLp _)
  have eq (f : H) (G : V) : ∀ᵐ x ∂volume, L f x = η x * f x ∧
      (M G + N f : V) x = η x • G x + f x • gradient η x := by
    have e₁ : L f =ᵐ[volume] fun x => R (ht.toLp _ x) (f x) := R.coeFn_holder _ _
    have e₂ : M G =ᵐ[volume] fun x => P (ht.toLp _ x) (G x) := P.coeFn_holder _ _
    have e₃ : N f =ᵐ[volume] fun x => P.flip (hd.toLp _ x) (f x) := P.flip.coeFn_holder _ _
    filter_upwards [e₁, e₂, e₃, ht.coeFn_toLp, hd.coeFn_toLp, Lp.coeFn_add (M G) (N f)]
      with x h₁ h₂ h₃ ht' hd' hsum
    rw [h₁, hsum, Pi.add_apply, h₂, h₃, ht', hd']
    exact ⟨rfl, rfl⟩
  refine ⟨L u, M g + N u, ?_, eq u g⟩
  obtain ⟨f, G, hw, hu, hg⟩ := test_approx hp
  have hlim := ((L.continuous.tendsto _).comp hu).prodMk_nhds
    (((M.continuous.tendsto _).comp hg).add ((N.continuous.tendsto _).comp hu))
  refine (testPairs U).isClosed_topologicalClosure.mem_of_tendsto hlim
    (Eventually.of_forall fun n => (testPairs U).le_topologicalClosure ?_)
  obtain ⟨v, hv, ev, eg⟩ := hw n
  refine ⟨η * v, ⟨hη.1.mul hv.1, hη.2.1.mul_right, tsupport_mul_subset_left.trans hη.2.2⟩,
    ?_, ?_⟩
  · filter_upwards [eq (f n) (G n), show f n =ᵐ[volume] v from ev] with x hx hv'
    exact hx.1.trans (by rw [hv']; rfl)
  · filter_upwards [eq (f n) (G n), show f n =ᵐ[volume] v from ev,
      show G n =ᵐ[volume] gradient v from eg] with x hx hv' hg'
    refine hx.2.trans ?_
    apply (toDual ℝ E).injective
    rw [hv', hg', map_add, map_smul, map_smul, toDual_gradient, toDual_gradient,
      toDual_gradient, (((hη.1.differentiable (by simp)) x).hasFDerivAt.mul
        ((hv.1.differentiable (by simp)) x).hasFDerivAt).fderiv]

/-- Suppose a Dirichlet pair `(u,g)` and an `L²` field `F` satisfy the weak eigenvalue
equation on `Ω`. For a smooth cutoff `η` compactly supported in `U ⊆ Ω` with `U + h ⊆ Ω`,
there is a pair representing `η` times the value difference and its product-rule gradient
that satisfies the weak equation against the corresponding flux and value differences. -/
public lemma difference_test (hp : (u, g) ∈ dirichlet Ω) (F : V) (μ : ℝ)
    (he : ∀ (w : H) (k : V), (w, k) ∈ dirichlet Ω → ⟪F, k⟫ = μ * ⟪u, w⟫)
    (hη : IsTestFunctionOn U η) (hs : U ⊆ Ω) (hs' : ∀ x ∈ U, x + h ∈ Ω) :
    ∃ (w : H) (k : V), (∀ᵐ x ∂volume, w x = η x * (shift h u - u : H) x ∧
      k x = η x • (shift h g - g : V) x + (shift h u - u : H) x • gradient η x) ∧
      ⟪shift h F - F, k⟫ = μ * ⟪shift h u - u, w⟫ := by
  have hy := shift_graph hp h (subset_univ _)
  have hz := dirichlet_mono (subset_univ Ω) hp
  have hd : (shift h u - u, shift h g - g) ∈ dirichlet univ := (dirichlet univ).sub_mem hy hz
  obtain ⟨w, k, hw, hwk⟩ := cut_graph hd hη
  have hback := shift_graph hw (-h) (U := Ω) (by
    intro x hx
    simpa using hs' (x + -h) hx)
  have hsame := dirichlet_mono hs hw
  refine ⟨w, k, hwk, ?_⟩
  rw [inner_sub_left, inner_sub_left, inner_shift, inner_shift, he _ _ hback, he _ _ hsame,
    mul_sub]

end MathlibExt.Analysis.TwoPhaseSquare
