/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControlHamiltonianLeOfOptimal
import DomainsTest.Biology.Epidemiology.StochasticSIRFokkerPlanckControl

/-! Tests for the minimum principle of Fokker–Planck control of a stochastic SIR epidemic.

* `hamiltonian_le_admissible`: an optimal control has at almost every time a Hamiltonian at most
  that of any other admissible control at the same time.
* `isBoundedLipschitzDomain_disc`: the unit disc of `ℝ²` is a bounded Lipschitz domain.
* `hamiltonian_le_disc`: every hypothesis holds on the unit disc for `T = 2`, the rates `b = 1/2`,
  `β = 2`, `δ = γ = 0`, the squared intensities `(S + 3, 1)`, the penalties `K = 3` and `G = 5`,
  the cost `ℓ(α, η, v) = (1 - α) + η + v`, the bounds `(1, 1, 1)`, `M = 2`, the control `(1, 0, 0)`
  that stops all infections, its state `f = 1` and the adjoint state `q(t) = 5 t - 13`.
* `hamiltonian_disc_lt`: there the Hamiltonian at `(1, 0, 0)` is smaller than at `(0, 0, 0)`, so
  the conclusion fails for the control `0`.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.CylinderSobolev
open MathlibExt.Analysis.PDE.NoFluxFokkerPlanckDiagonal (integral_eq_integral_initial)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)
open Domains.Biology.Epidemiology.StochasticSIRFokkerPlanckControl
open WantedExt.Biology.Epidemiology.StochasticSIRFokkerPlanckControlWanted

namespace DomainsTest.Biology.Epidemiology.StochasticSIRFokkerPlanckControlHamiltonianLeOfOptimal

public theorem hamiltonian_le_admissible (P : Params)
    {σsq : E 2 → (Fin 3 → ℝ) → Fin 2 → ℝ} {Ω : Set (E 2)} {T c M CK CG : ℝ}
    {ub : Fin 3 → ℝ} {ℓ : (Fin 3 → ℝ) → ℝ} {K : E 2 → ℝ} {G : ℝ → E 2 → ℝ} {f₀ : E 2 → ℝ}
    {Us : ℝ → Fin 3 → ℝ} {fs q : ℝ → E 2 → ℝ} {Dq D2q : Fin 2 → ℝ → E 2 → ℝ}
    (hΩ : IsBoundedLipschitzDomain Ω) (hT : 0 < T)
    (hσ : ∀ j, ContDiff ℝ 2 fun p : E 2 × (Fin 3 → ℝ) => σsq p.1 p.2 j)
    (hσw : ∀ x w w', σsq x w = σsq x w') (hc : 0 < c)
    (hell : ∀ x ∈ Ω, ∀ w ∈ controlBox ub, ∀ j, c ≤ σsq x w j) (hub : ∀ i, 0 ≤ ub i)
    (hℓc : ContinuousOn ℓ (controlBox ub)) (hK : Measurable K) (hKb : ∀ x, |K x| ≤ CK)
    (hG : Measurable (Function.uncurry G)) (hGb : ∀ t x, |G t x| ≤ CG)
    (hf₀ : MemLp f₀ 2 (volume.restrict Ω)) (hUs : Us ∈ admissibleControls T ub M)
    (hslack : ∀ i, eVariationOn (fun t => Us t i) (Icc 0 T) + ENNReal.ofReal (2 * ub i) ≤
      ENNReal.ofReal M)
    (hfs : IsStateSolution P σsq Ω T Us f₀ fs)
    (hopt : ∀ U ∈ admissibleControls T ub M, ∀ g : ℝ → E 2 → ℝ,
      IsStateSolution P σsq Ω T U f₀ g → cost ℓ K G Ω T fs Us ≤ cost ℓ K G Ω T g U)
    (hq : IsAdjointSolution P σsq Ω T Us K G q Dq D2q) {U : ℝ → Fin 3 → ℝ}
    (hU : U ∈ admissibleControls T ub M) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      hamiltonian P σsq ℓ Ω (fs t) (fun j => Dq j t) (fun j => D2q j t) (Us t) ≤
        hamiltonian P σsq ℓ Ω (fs t) (fun j => Dq j t) (fun j => D2q j t) (U t) := by
  filter_upwards [hamiltonian_le_of_optimal P hΩ hT hσ hσw hc hell hub hℓc hK hKb hG hGb hf₀ hUs
    hslack hfs hopt hq, ae_restrict_mem measurableSet_Ioo] with t h ht
  exact h _ (hU.1 t (Ioo_subset_Icc_self ht))

/-! ### The unit disc -/

private theorem abs_sqrt_sub_sqrt_le {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1 / 2) (hv : 0 ≤ v)
    (hv' : v ≤ 1 / 2) : |√(1 - u ^ 2) - √(1 - v ^ 2)| ≤ |u - v| := by
  have ha : 1 / 2 ≤ √(1 - u ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hb : 1 / 2 ≤ √(1 - v ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have ha2 : √(1 - u ^ 2) ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by nlinarith)
  have hb2 : √(1 - v ^ 2) ^ 2 = 1 - v ^ 2 := Real.sq_sqrt (by nlinarith)
  set a := √(1 - u ^ 2)
  set b := √(1 - v ^ 2)
  have e : (a - b) * (a + b) = -((u - v) * (u + v)) := by linear_combination ha2 - hb2
  have h : |a - b| * (a + b) = |u - v| * (u + v) :=
    calc |a - b| * (a + b) = |(a - b) * (a + b)| := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
      _ = |(u - v) * (u + v)| := by rw [e, abs_neg]
      _ = |u - v| * (u + v) := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ u + v)]
  nlinarith [abs_nonneg (a - b), abs_nonneg (u - v)]

public theorem isBoundedLipschitzDomain_disc :
    IsBoundedLipschitzDomain (Metric.ball (0 : E 2) 1) := by
  refine ⟨Metric.isOpen_ball, Metric.isBounded_ball, fun x₀ hx₀ => ?_⟩
  rw [frontier_ball (0 : E 2) one_ne_zero, mem_sphere_zero_iff_norm] at hx₀
  have hself : ⟪x₀, x₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hx₀, one_pow]
  obtain ⟨p, hp⟩ : ∃ p : E 2 → E 2, ∀ y, p y = y - ⟪y, x₀⟫ • x₀ := ⟨_, fun _ => rfl⟩
  have hsq : ∀ y, ‖p y‖ ^ 2 = ‖y‖ ^ 2 - ⟪y, x₀⟫ ^ 2 := fun y => by
    rw [hp, norm_sub_sq_real, inner_smul_right, norm_smul, hx₀, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hle : ∀ y, ‖p y‖ ≤ ‖y‖ := fun y => by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg y) |>.2
    linarith [hsq y, sq_nonneg ⟪y, x₀⟫]
  have hsub : ∀ y z, p y - p z = p (y - z) := fun y z => by
    rw [hp, hp, hp, inner_sub_left, sub_smul]
    abel
  refine ⟨1 / 2, by norm_num, -x₀, by rw [norm_neg, hx₀], 1,
    fun y => -√(1 - (min ‖p y‖ (1 / 2)) ^ 2), LipschitzWith.mk_one fun y z => ?_,
    fun y c => ?_, ?_⟩
  · rw [Real.dist_eq, neg_sub_neg, abs_sub_comm, dist_eq_norm]
    calc _ ≤ |min ‖p y‖ (1 / 2) - min ‖p z‖ (1 / 2)| :=
          abs_sqrt_sub_sqrt_le (by positivity) (min_le_right _ _) (by positivity)
            (min_le_right _ _)
      _ ≤ |‖p y‖ - ‖p z‖| := abs_inf_sub_inf_le_abs _ _ _
      _ ≤ ‖p y - p z‖ := abs_norm_sub_norm_le _ _
      _ ≤ ‖y - z‖ := by rw [hsub]; exact hle _
  · have h : p (y + c • -x₀) = p y := by
      rw [hp, hp, inner_add_left, real_inner_smul_left, inner_neg_left, hself]
      module
    simp only [h]
  · ext y
    rw [mem_inter_iff, and_comm]
    refine and_congr_right fun hy => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have h0 : p x₀ = 0 := by rw [hp, hself, one_smul, sub_self]
    have h1 : ‖p y‖ ≤ 1 / 2 := by
      have := hle (y - x₀)
      rw [← hsub, h0, sub_zero] at this
      linarith
    have h2 : 0 ≤ ⟪y, x₀⟫ := by
      have h3 := (abs_le.1 (abs_real_inner_le_norm (y - x₀) x₀)).1
      rw [hx₀, mul_one, inner_sub_left, hself] at h3
      linarith
    rw [mem_ball_zero_iff, inner_neg_right, neg_lt_neg_iff, min_eq_left h1, Real.lt_sqrt h2, hsq,
      ← sq_lt_one_iff₀ (norm_nonneg y)]
    constructor <;> intro h <;> linarith

/-! ### An explicit optimal control on the unit disc -/

/-- The rates `b = 1/2`, `β = 2` and `δ = γ = 0`. -/
public noncomputable def Pd : Params := ⟨1 / 2, 0, 2, 0⟩

/-- The squared noise intensities `(S + 3, 1)`. -/
public def σd (x : E 2) (_ : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0 + 3, 1]

/-- The cost `(1 - α) + η + v`. -/
public def ℓd (w : Fin 3 → ℝ) : ℝ := (1 - w 0) + w 1 + w 2

/-- The control value `(1, 0, 0)`, which stops all infections. -/
public def wd : Fin 3 → ℝ := ![1, 0, 0]

private theorem wd_mem : wd ∈ controlBox fun _ => 1 := fun i => by
  fin_cases i <;> simp [wd]

private theorem ℓd_wd : ℓd wd = 0 := by simp [ℓd, wd]

private theorem ℓd_nonneg {w : Fin 3 → ℝ} (hw : w ∈ controlBox fun _ => 1) : 0 ≤ ℓd w := by
  unfold ℓd
  linarith [(hw 0).2, (hw 1).1, (hw 2).1]

private theorem finite_disc : IsFiniteMeasure (volume.restrict (Metric.ball (0 : E 2) 1)) :=
  isFiniteMeasure_restrict.2 measure_ball_lt_top.ne

private theorem restrict_cylinder_disc : volume.restrict (cylinder 2 (Metric.ball (0 : E 2) 1)) =
    (volume.restrict (Ioo (0 : ℝ) 2)).prod (volume.restrict (Metric.ball (0 : E 2) 1)) := by
  rw [Measure.prod_restrict]
  rfl

private theorem flux_disc (x : E 2) (j : Fin 2) :
    (σd x wd j * 0 + partialDeriv j (fun y => σd y wd j) x * 1) / 2 - drift Pd x wd j * 1 = 0 := by
  have h : HasFDerivAt (fun y : E 2 => y 0 + 3) (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).hasFDerivAt.add_const 3
  fin_cases j
  · simp [partialDeriv, σd, h.fderiv, drift, Pd, wd]
  · simp [partialDeriv, σd, drift, Pd, wd]

private theorem neBot_ae_time : (ae (volume.restrict (Ioo (0 : ℝ) 2))).NeBot := by
  rw [ae_neBot, Ne, Measure.restrict_eq_zero]
  simp

private theorem isWeakDerivOn_single_const (r : ℝ) (j : Fin 2) :
    IsWeakDerivOn (Metric.ball (0 : E 2) 1) (Pi.single j 1) (fun _ => r) fun _ => 0 := by
  obtain ⟨-, -, -, -, -, h, -⟩ :=
    StochasticSIRFokkerPlanckControl.isAdjointSolution_affine Pd σd fun _ => wd
  have := neBot_ae_time
  obtain ⟨t, ht, hne⟩ := (h.and ((ae_restrict_mem measurableSet_Ioo).and
    ((measure_eq_zero_iff_ae_notMem.1 (measure_singleton (13 / 5 : ℝ))).filter_mono
      (ae_mono Measure.restrict_le_self)))).exists
  have hne' : -13 + 5 * t ≠ 0 := by
    linarith [hne.1.2] |> fun h : -13 + 5 * t < 0 => h.ne
  have hw := (ht j).1
  refine ⟨locallyIntegrableOn_const _, hw.2.1, fun ψ hψ => ?_⟩
  have e := hw.2.2 ψ hψ
  simp only [Pi.zero_apply, zero_mul, integral_zero, mul_zero, integral_const_mul] at e ⊢
  rw [(mul_eq_zero.1 e).resolve_left hne', mul_zero]

/-- The constant density `1` is the state of the constant control `(1, 0, 0)`. -/
public theorem isStateSolution_disc : IsStateSolution Pd σd (Metric.ball 0 1) 2 (fun _ => wd)
    (fun _ => 1) (fun _ _ => 1) := by
  have := finite_disc
  refine ⟨memLp_const 1, ?_, ?_, fun _ _ _ => 0, fun _ => MemLp.zero, ae_of_all _ fun t j => ?_,
    fun ψ _ t _ => ?_⟩
  · simpa using StochasticSIRFokkerPlanckControl.memCSobolev_affine (T := 2) 1 0
  · rw [restrict_cylinder_disc]
    exact memLp_const 1
  · exact isWeakDerivOn_single_const 1 j
  · have h : ∀ x : E 2, ∑ j, ((σd x wd j * 0 + partialDeriv j (fun y => σd y wd j) x * 1) / 2 -
        drift Pd x wd j * 1) * partialDeriv j ψ x = 0 := fun x =>
      Finset.sum_eq_zero fun j _ => by rw [flux_disc, zero_mul]
    simp only [h, integral_zero, sub_zero]

/-- By conservation of mass, every admissible control costs at least as much as `(1, 0, 0)`. -/
public theorem cost_disc_le {U : ℝ → Fin 3 → ℝ} (hU : U ∈ admissibleControls 2 (fun _ => 1) 2)
    {g : ℝ → E 2 → ℝ} (hg : IsStateSolution Pd σd (Metric.ball 0 1) 2 U (fun _ => 1) g) :
    cost ℓd (fun _ => 3) (fun _ _ => 5) (Metric.ball 0 1) 2 (fun _ _ => 1) (fun _ => wd) ≤
      cost ℓd (fun _ => 3) (fun _ _ => 5) (Metric.ball 0 1) 2 g U := by
  have := finite_disc
  have hm : ∀ t ∈ Icc (0 : ℝ) 2, ∫ x in Metric.ball (0 : E 2) 1, g t x =
      ∫ _ in Metric.ball (0 : E 2) 1, (1 : ℝ) := fun t ht =>
    integral_eq_integral_initial Metric.isBounded_ball measurableSet_ball hg ht
  have hgi : Integrable (fun z : ℝ × E 2 => g z.1 z.2) ((volume.restrict (Ioo (0 : ℝ) 2)).prod
      (volume.restrict (Metric.ball (0 : E 2) 1))) :=
    MemLp.integrable one_le_two (restrict_cylinder_disc ▸ hg.2.2.1)
  have hc : ∫ z in cylinder 2 (Metric.ball (0 : E 2) 1), g z.1 z.2 =
      ∫ _ in cylinder 2 (Metric.ball (0 : E 2) 1), (1 : ℝ) := by
    rw [restrict_cylinder_disc, integral_prod _ hgi, integral_prod _ (integrable_const _)]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => hm t (Ioo_subset_Icc_self ht)
  have hℓ : 0 ≤ ∫ t in Ioo (0 : ℝ) 2, ℓd (U t) :=
    setIntegral_nonneg measurableSet_Ioo fun t ht => ℓd_nonneg (hU.1 t (Ioo_subset_Icc_self ht))
  unfold cost
  simp only [integral_const_mul, hc, hm 2 ⟨zero_le_two, le_rfl⟩, ℓd_wd, integral_zero]
  linarith

public theorem hamiltonian_le_disc {w : Fin 3 → ℝ} (hw : w ∈ controlBox fun _ => 1) :
    hamiltonian Pd σd ℓd (Metric.ball 0 1) (fun _ => 1) 0 0 wd ≤
      hamiltonian Pd σd ℓd (Metric.ball 0 1) (fun _ => 1) 0 0 w := by
  have := finite_disc
  have := neBot_ae_time
  have hx : ContDiff ℝ 2 fun p : E 2 × (Fin 3 → ℝ) => p.1 0 :=
    (EuclideanSpace.proj 0 : E 2 →L[ℝ] ℝ).contDiff.comp contDiff_fst
  have h := hamiltonian_le_of_optimal (c := 1) (M := 2) (CK := 3) (CG := 5) (Us := fun _ => wd)
    (fs := fun _ _ => 1) (Dq := 0) (D2q := 0) Pd isBoundedLipschitzDomain_disc two_pos
    (fun j => by
      fin_cases j
      exacts [hx.add contDiff_const, contDiff_const])
    (fun _ _ _ => rfl) one_pos
    (fun x hx w _ j => by
      rw [mem_ball_zero_iff] at hx
      have h := (abs_le.1 ((PiLp.norm_apply_le x 0).trans hx.le)).1
      fin_cases j
      · change 1 ≤ x 0 + 3
        linarith
      · exact le_rfl)
    (fun _ => zero_le_one) (by unfold ℓd; fun_prop) measurable_const (fun _ => by norm_num)
    measurable_const (fun _ _ => by norm_num) (memLp_const 1) (const_mem_admissibleControls wd_mem)
    (fun i => by
      rw [eVariationOn.constant_on]
      · simp
      · rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
        rfl)
    isStateSolution_disc (fun U hU g hg => cost_disc_le hU hg)
    (StochasticSIRFokkerPlanckControl.isAdjointSolution_affine Pd σd fun _ => wd)
  obtain ⟨_, ht⟩ := h.exists
  exact ht w hw

public theorem hamiltonian_disc_lt :
    hamiltonian Pd σd ℓd (Metric.ball 0 1) (fun _ => 1) 0 0 wd <
      hamiltonian Pd σd ℓd (Metric.ball 0 1) (fun _ => 1) 0 0 0 := by
  simp [hamiltonian, ℓd, wd]

end DomainsTest.Biology.Epidemiology.StochasticSIRFokkerPlanckControlHamiltonianLeOfOptimal
