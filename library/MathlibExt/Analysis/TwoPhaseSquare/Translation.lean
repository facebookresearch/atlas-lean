/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.TwoPhaseSquare.Shifts
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local translation estimates for the flux

Test the two translated weak equations by the value difference times a squared cutoff.
Absorb the cross term using the increment inequality, without differentiating the coefficient.
-/

open MeasureTheory Set Filter Topology Function Metric InnerProductSpace
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)

variable {Ω K U : Set E} {u : H} {g : V} {η : E → ℝ} {h : E}

/-- A compact subset of an open planar set admits a smooth cutoff between zero and one,
equal to one on the compact set and supported compactly in the open set. -/
public lemma cutoff (ho : IsOpen Ω) (hK : IsCompact K) (hs : K ⊆ Ω) :
    ∃ η : E → ℝ, IsTestFunctionOn Ω η ∧ (∀ x, η x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, η x = 1 := by
  obtain ⟨r, hr, hr'⟩ := hK.exists_cthickening_subset_open ho hs
  obtain ⟨f, hf, hR, hS, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (show IsOpen (thickening r K) from isOpen_thickening) hK.isClosed (self_subset_thickening hr _)
  have hsub : tsupport f ⊆ cthickening r K := by
    rw [tsupport, hS]
    exact closure_thickening_subset_cthickening _ _
  exact ⟨f, ⟨hf, HasCompactSupport.of_support_subset_isCompact hK.cthickening
    ((subset_tsupport f).trans hsub), hsub.trans hr'⟩, fun x => hR (mem_range_self x),
    fun x hx => (h1 x).mp hx⟩

private lemma absorb {M : ℝ} (μ t d : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (X Z P : E)
    (hP : ‖P‖ ≤ M) (h : ‖X‖ ^ 2 ≤ ⟪X, Z⟫) :
    t ^ 2 * ‖X‖ ^ 2 ≤ 2 * (⟪X, t ^ 2 • Z + d • ((2 * t) • P)⟫ - μ * (d * (t ^ 2 * d))) +
      (4 * M ^ 2 + 2 * |μ|) * d ^ 2 := by
  have hcross : -(t * ‖X‖ * (|d| * M)) ≤ d * t * ⟪X, P⟫ := by
    rw [neg_le]
    have he := neg_le_abs (d * t * ⟪X, P⟫)
    rw [abs_mul, abs_mul, abs_of_nonneg ht.1] at he
    have hl := (abs_real_inner_le_norm X P).trans
      (mul_le_mul_of_nonneg_left hP (norm_nonneg _))
    exact he.trans ((mul_le_mul_of_nonneg_left hl (mul_nonneg (abs_nonneg _) ht.1)).trans_eq
      (by ring))
  have hp : μ * t ^ 2 ≤ |μ| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith [ht.1, ht.2]))
  have hs := sq_nonneg (t * ‖X‖ - 2 * |d| * M)
  have hsq : |d| ^ 2 * M ^ 2 = d ^ 2 * M ^ 2 := by rw [sq_abs]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  linarith only [hs, hsq, hcross, mul_le_mul_of_nonneg_left h (sq_nonneg t),
    mul_le_mul_of_nonneg_right hp (sq_nonneg d)]

private lemma gradient_square (hη : IsTestFunctionOn U η) (x : E) :
    gradient (η * η) x = (2 * η x) • gradient η x := by
  have hd := ((hη.1.differentiable (by simp)) x).hasFDerivAt
  apply (toDual ℝ E).injective
  rw [map_smul, toDual_gradient, toDual_gradient, (hd.mul hd).fderiv, two_mul, add_smul]

private lemma estimate {M : ℝ} {D : Set E} (F : V) (μ : ℝ) (hη : IsTestFunctionOn U η)
    (ht : ∀ x, η x ∈ Icc (0 : ℝ) 1) (hone : ∀ x ∈ K, η x = 1) (hK : IsCompact K)
    (hb : ∀ x, ‖gradient η x‖ ≤ M) (hs : U ⊆ Ω) (hs' : ∀ x ∈ U, x + h ∈ Ω)
    (hd : ∀ᵐ x ∂volume, x ∈ D)
    (hm : ∀ x ∈ Ω, x ∈ D → ∀ y ∈ Ω, y ∈ D → ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, g x - g y⟫)
    {w : H} {k : V} (hw : ∀ᵐ x ∂volume, w x = (η * η) x * (shift h u - u : H) x ∧
      k x = (η * η) x • (shift h g - g : V) x + (shift h u - u : H) x • gradient (η * η) x)
    (he : ⟪shift h F - F, k⟫ = μ * ⟪shift h u - u, w⟫) :
    (∫ x in K, ‖F (x + h) - F x‖ ^ 2) ≤ (4 * M ^ 2 + 2 * |μ|) * ‖shift h u - u‖ ^ 2 := by
  let X := shift h F - F
  let Z := shift h g - g
  let d := shift h u - u
  let C := 4 * M ^ 2 + 2 * |μ|
  have hC : 0 ≤ C := by unfold C; positivity
  have hI := L2.integrable_inner (𝕜 := ℝ) X k
  have hJ := (L2.integrable_inner (𝕜 := ℝ) d w).const_mul μ
  have hL := ((Lp.memLp d).integrable_sq).const_mul C
  have hX := (Lp.memLp X).norm.integrable_sq.indicator hK.measurableSet
  have hij := ((hI.sub hJ).const_mul 2).add hL
  have ha : ∀ᵐ x ∂volume, X x = F (x + h) - F x ∧ Z x = g (x + h) - g x := by
    filter_upwards [Lp.coeFn_sub (shift h F) F, Lp.coeFn_sub (shift h g) g,
      shift_ae h F, shift_ae h g] with x hx hz hx' hz'
    simp only [X, Z, hx, hz, Pi.sub_apply, hx', hz', and_self]
  have step : (∫ x, K.indicator (fun y => ‖X y‖ ^ 2) x) ≤
      ∫ x, 2 * (⟪X x, k x⟫ - μ * ⟪d x, w x⟫) + C * (d x) ^ 2 := by
    apply integral_mono_ae hX hij
    filter_upwards [ha, hw, hd, (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hd]
      with x hx hw' hdx hdx'
    change K.indicator (fun y => ‖X y‖ ^ 2) x ≤
      2 * (⟪X x, k x⟫ - μ * ⟪d x, w x⟫) + C * d x ^ 2
    have hleft : K.indicator (fun y => ‖X y‖ ^ 2) x ≤ η x ^ 2 * ‖X x‖ ^ 2 := by
      by_cases hk : x ∈ K
      · simp [hk, hone x hk]
      · rw [indicator_of_notMem hk]; positivity
    refine hleft.trans ?_
    change w x = η x * η x * d x ∧ k x = (η x * η x) • Z x + d x • gradient (η * η) x at hw'
    rw [hw'.1, hw'.2, gradient_square hη, ← sq, Real.inner_apply]
    by_cases hu : x ∈ U
    · refine absorb μ (η x) (d x) (ht x) (X x) (Z x) (gradient η x) (hb x) ?_
      rw [hx.1, hx.2]
      exact hm _ (hs' x hu) hdx' _ (hs hu) hdx
    · have hz := image_eq_zero_of_notMem_tsupport (show x ∉ tsupport η from
        fun h => hu (hη.2.2 h))
      simp [hz, mul_nonneg hC (sq_nonneg (d x))]
  have eq : (∫ x in K, ‖F (x + h) - F x‖ ^ 2) = ∫ x in K, ‖X x‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae ha] with x hx
    rw [hx.1]
  have hsub : Integrable (fun x => ⟪X x, k x⟫ - μ * ⟪d x, w x⟫) := hI.sub hJ
  rw [integral_indicator hK.measurableSet, integral_add (hsub.const_mul 2) hL,
    integral_const_mul, integral_sub hI hJ, integral_const_mul, integral_const_mul,
    ← L2.inner_def, ← L2.inner_def, ← mass_eq (u := d) (v := ⇑d) EventuallyEq.rfl] at step
  change ⟪X, k⟫ = μ * ⟪d, w⟫ at he
  rw [he, sub_self, mul_zero, zero_add] at step
  exact eq.trans_le step

/-- Suppose a Dirichlet pair on an open planar set satisfies the weak equation with a real
multiplier and an `L²` flux, and on one full-measure set of interior points the flux-gradient
increment pairing dominates the squared flux increment. On each compact interior subset the
integral of the squared flux increment is bounded by a constant times the squared step length
for all sufficiently small translations. -/
public theorem flux_translation (ho : IsOpen Ω) (hp : (u, g) ∈ dirichlet Ω) (F : V) (μ : ℝ)
    (he : ∀ (w : H) (k : V), (w, k) ∈ dirichlet Ω → ⟪F, k⟫ = μ * ⟪u, w⟫)
    (hm : ∃ D : Set E, (∀ᵐ x ∂volume, x ∈ D) ∧ ∀ x ∈ Ω, x ∈ D → ∀ y ∈ Ω, y ∈ D →
      ‖F x - F y‖ ^ 2 ≤ ⟪F x - F y, g x - g y⟫) (hK : IsCompact K) (hs : K ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝 (0 : E), (∫ x in K, ‖F (x + h) - F x‖ ^ 2) ≤ C * ‖h‖ ^ 2 := by
  obtain ⟨D, hd, hmono⟩ := hm
  obtain ⟨η, hη, ht, hone⟩ := cutoff ho hK hs
  obtain ⟨M, hM⟩ := (hη.2.1.fderiv ℝ).exists_bound_of_continuous
    (hη.1.continuous_fderiv (by simp))
  have hb (x) : ‖gradient η x‖ ≤ M := by
    rw [← (toDual ℝ E).norm_map, toDual_gradient]
    exact hM x
  let U := tsupport η
  have hU : IsCompact U := hη.2.1
  have htU : IsTestFunctionOn U η := ⟨hη.1, hη.2.1, Subset.rfl⟩
  have htU' : IsTestFunctionOn U (η * η) :=
    ⟨hη.1.mul hη.1, hη.2.1.mul_right, tsupport_mul_subset_left⟩
  obtain ⟨r, hr, hr'⟩ := hU.exists_thickening_subset_open ho hη.2.2
  refine ⟨(4 * M ^ 2 + 2 * |μ|) * ‖g‖ ^ 2, by positivity, ?_⟩
  filter_upwards [ball_mem_nhds (0 : E) hr] with h hh
  have hs' (x) (hx : x ∈ U) : x + h ∈ Ω := by
    apply hr'
    apply ball_subset_thickening hx
    simpa [mem_ball, dist_eq_norm] using hh
  obtain ⟨w, k, hw, he'⟩ := difference_test hp F μ he htU' hη.2.2 hs'
  refine (estimate F μ htU ht hone hK hb hη.2.2 hs' hd hmono hw he').trans ?_
  exact (mul_le_mul_of_nonneg_left (shift_value hp h)
    (by positivity : 0 ≤ 4 * M ^ 2 + 2 * |μ|)).trans_eq (by ring)

end MathlibExt.Analysis.TwoPhaseSquare
