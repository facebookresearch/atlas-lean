/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Exchange
import MathlibExt.Analysis.TwoPhaseSquare.Translation
import MathlibExt.Analysis.TwoPhaseSquare.Transport
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak curl of the selected gradient

The rotated gradient is divergence free on the whole plane. The reciprocal conductivity
times the rotated flux is precisely that field, so binary transport gives the local curl
identity for the flux and hence for the gradient restricted to the selected material.
-/

open MeasureTheory Set Filter Topology Function InnerProductSpace
open MathlibExt.Analysis.TwoPhaseEigenvalueOptimalDesignOWR12180Problem001Wanted
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)
local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

variable {Ω A : Set E} {a : ℝ} {u : H} {g : V} {φ : E → ℝ}

private def turn : E →L[ℝ] E :=
  ((EuclideanSpace.proj (𝕜 := ℝ) 1).smulRight e₀) -
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).smulRight e₁)

private lemma turn_norm (x : E) : ‖turn x‖ = ‖x‖ := by
  change ‖x 1 • e₀ - x 0 • e₁‖ = ‖x‖
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

/-- Pair a real test function's derivative with the clockwise quarter-turn of an `L²` field
on the plane, using the global integral. -/
@[expose] public def curlTest (φ : E → ℝ) (g : V) : ℝ :=
  ∫ x, fderiv ℝ φ x (g x 1 • e₀ - g x 0 • e₁)

/-- For each smooth compactly supported test on the plane, the curl pairing on `L²` fields
is represented by a continuous real linear functional. -/
public lemma curl_repr (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ L : V →L[ℝ] ℝ, ∀ g, curlTest φ g = L g := by
  obtain ⟨_, k, -, ek⟩ := test_lift (Ω := univ) (v := φ) ⟨hφ, hc, subset_univ _⟩
  refine ⟨(toDual ℝ V k).comp (turn.compLpL 2 volume), fun g => ?_⟩
  change curlTest φ g = ⟪k, turn.compLp g⟫
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ek, turn.coeFn_compLp g] with x hx ex
  rw [hx, ex, inner_gradient_left]
  rfl

private lemma mixed (hφ : ContDiff ℝ ∞ φ) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ φ y v) x w = fderiv ℝ (fun y => fderiv ℝ φ y w) x v := by
  have hd := ((contDiff_infty_iff_fderiv.mp hφ).2.differentiable (by simp) x).hasFDerivAt
  rw [(hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v x)).fderiv,
    (hd.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w x)).fderiv]
  have he := hφ.contDiffAt.isSymmSndFDerivAt (x := x) (by simp)
  simpa using he w v

private lemma curl_gradient {v : E → ℝ} (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ x, fderiv ℝ φ x (turn (gradient v x))) = 0 := by
  let D (i : E) (f : E → ℝ) (x : E) := fderiv ℝ f x i
  have d (i : E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D i f) :=
    (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const
  have c (i : E) {f : E → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (D i f) :=
    (hf.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ => L i) (by simp)
  have hi (i j : E) : Integrable (fun x => D i φ x * D j v x) :=
    ((d i hφ).continuous.mul (d j hv).continuous).integrable_of_hasCompactSupport (c i hc).mul_right
  have ibp (i j : E) : (∫ x, D i φ x * D j v x) = -∫ x, D j (D i φ) x * v x := by
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (((d j (d i hφ)).continuous.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left)
      (hi i j) (((d i hφ).continuous.mul hv.continuous).integrable_of_hasCompactSupport
        hvc.mul_left)
      (fun x _ => (d i hφ).differentiable (by simp) x) (fun x _ => hv.differentiable (by simp) x)
  have hcoord (i : Fin 2) (x : E) : gradient v x i = D (EuclideanSpace.single i 1) v x := by
    unfold D
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
    simp
  have e (x) : fderiv ℝ φ x (turn (gradient v x)) =
      D e₀ φ x * D e₁ v x - D e₁ φ x * D e₀ v x := by
    change fderiv ℝ φ x (gradient v x 1 • e₀ - gradient v x 0 • e₁) = _
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hcoord, hcoord]
    unfold D
    ring
  simp_rw [e]
  rw [integral_sub (hi _ _) (hi _ _), ibp, ibp,
    show D e₁ (D e₀ φ) = D e₀ (D e₁ φ) from funext fun x => mixed hφ x _ _, sub_self]

private lemma curl_dirichlet (h : (u, g) ∈ dirichlet Ω) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) : curlTest φ g = 0 := by
  obtain ⟨f, G, hw, -, hg⟩ := test_approx h
  obtain ⟨L, hL⟩ := curl_repr hφ hc
  rw [hL]
  refine tendsto_nhds_unique ((L.continuous.tendsto _).comp hg)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
  obtain ⟨v, hv, -, eg⟩ := hw n
  change 0 = L (G n)
  rw [← hL, ← curl_gradient hv.1 hv.2.1 hφ hc]
  refine integral_congr_ae ?_
  filter_upwards [show G n =ᵐ[volume] gradient v from eg] with x hx
  change fderiv ℝ φ x (turn (gradient v x)) = fderiv ℝ φ x (turn (G n x))
  rw [hx]

private lemma curl_flux (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (ha : 0 < a) (ha' : a < 1)
    (hA : MeasurableSet A) (hs : A ⊆ Ω) (h : (u, g) ∈ dirichlet Ω) (hu : ‖u‖ = 1)
    (he : ⟪flux a hA g, g⟫ = firstEigenvalue Ω (twoPhase a 1 A))
    (hmin : ∀ B ⊆ Ω, MeasurableSet B → volume.real B ≤ volume.real A →
      firstEigenvalue Ω (twoPhase a 1 A) ≤ firstEigenvalue Ω (twoPhase a 1 B))
    (hφ : IsTestFunctionOn Ω φ) : curlTest φ (flux a hA g) = 0 := by
  classical
  let F := flux a hA g
  let b (x : E) := turn (F x)
  let d (x : E) := if x ∈ A then a⁻¹ else 1
  have hd : Measurable d := Measurable.ite hA measurable_const measurable_const
  have hb' : Measurable b := turn.continuous.measurable.comp (Lp.stronglyMeasurable F).measurable
  have hval (x) : d x = a⁻¹ ∨ d x = 1 := by unfold d; split <;> simp
  have hdiv (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
      (∫ x, d x * fderiv ℝ ψ x (b x)) = 0 := by
    rw [← curl_dirichlet h hψ hc]
    apply integral_congr_ae
    filter_upwards [flux_ae a hA g] with x hx
    change d x * fderiv ℝ ψ x (turn (flux a hA g x)) = fderiv ℝ ψ x (turn (g x))
    rw [hx, map_smul, map_smul, smul_eq_mul]
    by_cases hx : x ∈ A <;> simp [d, hx, ha.ne']
  have hm := flux_monotone ho hb ha ha' hA hs h hu he hmin
  obtain ⟨C, hC, hstep⟩ := flux_translation ho h F _
    (fun _ _ hw => weak_equation ha ha'.le hA h hu he hw) hm hφ.2.1 hφ.2.2
  apply binary_transport hφ.1 hφ.2.1 (turn.comp_memLp F) hb' hd (inv_pos.mpr ha) one_pos
    (by simp [ha'.ne]) hval hdiv
  refine ⟨C, hC, ?_⟩
  filter_upwards [hstep] with y hy
  simpa only [comp_apply, ← map_sub, turn_norm] using hy

/-- In a bounded open planar set, suppose the measurable phase `A` inside it minimizes the
first eigenvalue for conductivities `0 < a < 1` and `1` among all measurable phases of at most
its area. For any normalized minimizing Dirichlet pair, the restriction of its gradient to `A`
has vanishing curl against all smooth tests supported compactly inside the domain. -/
public theorem selected_curl (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (ha : 0 < a) (ha' : a < 1) (hA : MeasurableSet A) (hs : A ⊆ Ω)
    (h : (u, g) ∈ dirichlet Ω) (hu : ‖u‖ = 1)
    (he : ⟪flux a hA g, g⟫ = firstEigenvalue Ω (twoPhase a 1 A))
    (hmin : ∀ B ⊆ Ω, MeasurableSet B → volume.real B ≤ volume.real A →
      firstEigenvalue Ω (twoPhase a 1 A) ≤ firstEigenvalue Ω (twoPhase a 1 B))
    (hφ : IsTestFunctionOn Ω φ) : curlTest φ (part hA g) = 0 := by
  have hf := curl_flux ho hb ha ha' hA hs h hu he hmin hφ
  have hg := curl_dirichlet h hφ.1 hφ.2.1
  obtain ⟨L, hL⟩ := curl_repr hφ.1 hφ.2.1
  rw [hL] at hf hg ⊢
  change L (g - (1 - a) • part hA g) = 0 at hf
  rw [map_sub, map_smul, smul_eq_mul, hg, zero_sub, neg_eq_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr ha'.ne')

end MathlibExt.Analysis.TwoPhaseSquare
