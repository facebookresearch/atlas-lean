/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Split
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# The form domain of the nutrient model

The Hilbert norm counts the value and the three weak partial derivatives. Compactly
supported tests identify derivatives, but the functions in the form domain have no
boundary restriction. In particular, the tests of the evolution equations need not
vanish on the boundary.
-/

@[expose] public noncomputable section

namespace Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Neumann

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardNutrient

variable {Ω : Set (E 3)}

/-- The model's bounded connected regular sublevel set is open and its restricted volume
is finite and nonzero. -/
theorem domain (hΩ : IsBoundedC2Domain Ω) :
    IsOpen Ω ∧ IsFiniteMeasure (volume.restrict Ω) ∧ volume.restrict Ω ≠ 0 := by
  obtain ⟨hc, hb, g, hg, rfl, -⟩ := hΩ
  have ho := isOpen_lt hg.continuous (continuous_const (y := (0 : ℝ)))
  exact ⟨ho, isFiniteMeasure_restrict.2 hb.measure_lt_top.ne,
    mt Measure.restrict_eq_zero.mp (ho.measure_pos volume hc.nonempty).ne'⟩

/-- A real square-integrable field on the spatial domain. -/
abbrev H (Ω : Set (E 3)) := Lp ℝ 2 (volume.restrict Ω)

/-- The value slot `none` and three gradient slots `some i`, with the Hilbert sum norm. -/
abbrev Slots (Ω : Set (E 3)) := PiLp 2 (fun _ : Option (Fin 3) => H Ω)

private theorem partial_cont {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Continuous (partialDeriv i f) :=
  (hf.continuous_fderiv (by simp)).clm_apply continuous_const

private theorem partial_compact {f : E 3 → ℝ} (hf : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (partialDeriv i f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : E 3 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) (by simp)

/-- A smooth test with compact support in the domain is square-integrable there by
`Continuous.memLp_of_hasCompactSupport`. -/
theorem test_l2 {φ : E 3 → ℝ} (h : IsTestFunctionOn Ω φ) :
    MemLp φ 2 (volume.restrict Ω) := h.1.continuous.memLp_of_hasCompactSupport h.2.1

/-- Every first partial derivative of a smooth test compactly supported in the domain
is square-integrable there by `Continuous.memLp_of_hasCompactSupport`. -/
theorem partial_l2 {φ : E 3 → ℝ} (h : IsTestFunctionOn Ω φ) (i : Fin 3) :
    MemLp (partialDeriv i φ) 2 (volume.restrict Ω) :=
  (partial_cont h.1 i).memLp_of_hasCompactSupport (partial_compact h.2.1 i)

/-- The weak-gradient graph: the distributional derivative equations are closed
linear conditions on the four slots. -/
def V (Ω : Set (E 3)) : ClosedSubmodule ℝ (Slots Ω) where
  carrier := {w | ∀ i : Fin 3, ∀ φ : E 3 → ℝ, ∀ h : IsTestFunctionOn Ω φ,
    ⟪w none, (partial_l2 h i).toLp _⟫ = -⟪w (some i), (test_l2 h).toLp _⟫}
  zero_mem' := by intro i φ h; simp
  add_mem' := by
    intro u v hu hv i φ h
    simp only [PiLp.add_apply, inner_add_left, hu i φ h, hv i φ h, neg_add]
  smul_mem' := by
    intro c u hu i φ h
    simp only [PiLp.smul_apply, real_inner_smul_left, hu i φ h, mul_neg]
  isClosed' := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun φ => isClosed_iInter fun h =>
      isClosed_eq ((PiLp.continuous_apply 2 _ none).inner continuous_const)
        ((PiLp.continuous_apply 2 _ (some i)).inner continuous_const).neg

/-- The field component of the graph. -/
def value (Ω : Set (E 3)) : V Ω →L[ℝ] H Ω :=
  (PiLp.proj 2 _ none).comp (V Ω).toSubmodule.subtypeL

/-- The weak partial derivative in direction `i` of a graph element. -/
def grad (Ω : Set (E 3)) (i : Fin 3) : V Ω →L[ℝ] H Ω :=
  (PiLp.proj 2 _ (some i)).comp (V Ω).toSubmodule.subtypeL

/-- By `L2.inner_def`, the real `L²` pairing on any measure space is the integral of the
product of any almost everywhere equal representatives. -/
theorem pairing {α : Type} [MeasurableSpace α] {μ : Measure α} {a b : Lp ℝ 2 μ}
    {u v : α → ℝ} (ha : ⇑a =ᵐ[μ] u) (hb : ⇑b =ᵐ[μ] v) : ⟪a, b⟫ = ∫ x, u x * v x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha, hb] with x hx hy
  rw [Real.inner_apply, hx, hy]

/-- On representatives of the four slots, graph membership is equivalent to the
model's square-integrable weak-gradient condition. -/
theorem mem_iff {w : Slots Ω} {u : E 3 → ℝ} {Du : Fin 3 → E 3 → ℝ}
    (hu : ⇑(w none) =ᵐ[volume.restrict Ω] u)
    (hd : ∀ i, ⇑(w (some i)) =ᵐ[volume.restrict Ω] Du i) :
    w ∈ V Ω ↔ IsL2WeakGradientOn Ω u Du := by
  constructor
  · intro hw
    refine ⟨(Lp.memLp _).ae_eq hu, fun i => ⟨(Lp.memLp _).ae_eq (hd i), fun φ h => ?_⟩⟩
    rw [← pairing hu (partial_l2 h i).coeFn_toLp, ← pairing (hd i) (test_l2 h).coeFn_toLp]
    exact hw i φ h
  · intro hw i φ h
    rw [pairing hu (partial_l2 h i).coeFn_toLp, pairing (hd i) (test_l2 h).coeFn_toLp]
    exact (hw.2 i).2 φ h

/-- Bundle the model's square-integrable field and its three weak derivatives. -/
def bundle {u : E 3 → ℝ} {Du : Fin 3 → E 3 → ℝ} (h : IsL2WeakGradientOn Ω u Du) : V Ω :=
  ⟨WithLp.toLp 2 (fun i => Option.elim i (h.1.toLp u) fun j => (h.2 j).1.toLp (Du j)),
    (mem_iff h.1.coeFn_toLp (fun i => (h.2 i).1.coeFn_toLp)).2 h⟩

/-- Compactly supported smooth tests separate the spatial `L²` classes on an open set. -/
theorem separate (hΩ : IsOpen Ω) (f : H Ω)
    (hf : ∀ φ : E 3 → ℝ, ∀ h : IsTestFunctionOn Ω φ, ⟪f, (test_l2 h).toLp _⟫ = 0) :
    f = 0 := by
  have hl : LocallyIntegrableOn (⇑f) Ω := by
    refine (locallyIntegrableOn_iff hΩ.isLocallyClosed).2 fun k hk hkc => ?_
    have : IsFiniteMeasure (volume.restrict k) := isFiniteMeasure_restrict.2 hkc.measure_lt_top.ne
    exact ((Lp.memLp f).mono_measure (Measure.restrict_mono_set _ hk)).integrable (by norm_num)
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 _).symm
  apply (ae_restrict_iff' hΩ.measurableSet).2
  apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hl
  intro φ hs hc ht
  have h : IsTestFunctionOn Ω φ := ⟨hs, hc, ht⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) (by
    intro x hx
    simp [image_eq_zero_of_notMem_tsupport (mt (@ht x) hx)])]
  simpa only [smul_eq_mul, mul_comm] using
    (pairing (a := f) (u := ⇑f) EventuallyEq.rfl (test_l2 h).coeFn_toLp).symm.trans (hf φ h)

/-- On an open domain the value uniquely determines all weak derivative slots. -/
theorem value_injective (hΩ : IsOpen Ω) : Function.Injective (value Ω) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  apply Subtype.ext
  apply PiLp.ext
  rintro (_ | i)
  · exact hv
  · apply separate hΩ (grad Ω i v)
    intro φ h
    have e : ⟪value Ω v, (partial_l2 h i).toLp _⟫ = -⟪grad Ω i v, (test_l2 h).toLp _⟫ :=
      v.property i φ h
    simpa [hv] using e.symm

/-- The squared Hilbert norm splits into the squared norms of the field and its derivatives. -/
theorem norm_sq (v : V Ω) : ‖v‖ ^ 2 = ‖value Ω v‖ ^ 2 + ∑ i, ‖grad Ω i v‖ ^ 2 := by
  change ‖v.val‖ ^ 2 = _
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_option]
  rfl

/-- The graph norm squared as a single integral over the spatial domain. -/
theorem bundle_norm_sq {u : E 3 → ℝ} {Du : Fin 3 → E 3 → ℝ} (h : IsL2WeakGradientOn Ω u Du) :
    ‖bundle h‖ ^ 2 = ∫ x in Ω, (u x ^ 2 + ∑ i, Du i x ^ 2) := by
  have sqint {g : E 3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).1 hg
  have sqeq {g : E 3 → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
      ‖hg.toLp g‖ ^ 2 = ∫ x in Ω, g x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, pairing hg.coeFn_toLp hg.coeFn_toLp]
    simp only [sq]
  have hd : ∀ i ∈ Finset.univ, Integrable (fun x => Du i x ^ 2) (volume.restrict Ω) :=
    fun i _ => sqint (h.2 i).1
  rw [norm_sq, integral_add (sqint h.1) (integrable_finsetSum _ hd), integral_finsetSum _ hd]
  exact congrArg₂ (· + ·) (sqeq h.1) (Finset.sum_congr rfl fun i _ => sqeq (h.2 i).1)

private theorem continuous_l2 (hb : Bornology.IsBounded Ω) {f : E 3 → ℝ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  exact ((hf.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- On a bounded set a smooth function and its classical partials satisfy the weak-gradient
condition, with no support condition on the function. -/
theorem smooth_weak (hb : Bornology.IsBounded Ω) {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsL2WeakGradientOn Ω f (fun i => partialDeriv i f) := by
  refine ⟨continuous_l2 hb hf.continuous, fun i =>
    ⟨continuous_l2 hb (partial_cont hf i), fun φ h => ?_⟩⟩
  have hz (x : E 3) (hx : x ∉ Ω) : φ =ᶠ[𝓝 x] fun _ => 0 :=
    notMem_tsupport_iff_eventuallyEq.mp (mt (@h.2.2 x) hx)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    simp [partialDeriv, (hz x hx).fderiv_eq]),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [(hz x hx).eq_of_nhds])]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := f) (g := φ)
    (v := EuclideanSpace.single i 1)
    (((partial_cont hf i).mul h.1.continuous).integrable_of_hasCompactSupport h.2.1.mul_left)
    ((hf.continuous.mul (partial_cont h.1 i)).integrable_of_hasCompactSupport
      (partial_compact h.2.1 i).mul_left)
    ((hf.continuous.mul h.1.continuous).integrable_of_hasCompactSupport h.2.1.mul_left)
    (fun x _ => hf.differentiable (by simp) x) (fun x _ => h.1.differentiable (by simp) x)

/-- Restriction of a global smooth function to the form domain of a bounded set. -/
def smooth (hb : Bornology.IsBounded Ω) (f : {f : E 3 → ℝ // ContDiff ℝ ∞ f}) : V Ω :=
  bundle (smooth_weak hb f.2)

/-- If global smooth restrictions are dense in the graph norm on a bounded open set,
the model's dual norm of a square-integrable representative is the norm of its image
under the adjoint of the value map. -/
theorem dual_eq (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hd : DenseRange (smooth hb))
    {f : E 3 → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    h1DualNorm Ω f = ‖(value Ω).adjoint (hf.toLp f)‖ := by
  let y := (value Ω).adjoint (hf.toLp f)
  let S := (fun ζ => ∫ x in Ω, f x * ζ x) '' {ζ | ContDiff ℝ ∞ ζ ∧ h1NormSq Ω ζ ≤ 1}
  have rep (g : {g : E 3 → ℝ // ContDiff ℝ ∞ g}) :
      ⇑(value Ω (smooth hb g)) =ᵐ[volume.restrict Ω] g.val := (smooth_weak hb g.2).1.coeFn_toLp
  have eq (g : {g : E 3 → ℝ // ContDiff ℝ ∞ g}) :
      ⟪y, smooth hb g⟫ = ∫ x in Ω, f x * g.val x :=
    ((value Ω).adjoint_inner_left _ _).trans (pairing hf.coeFn_toLp (rep g))
  have norm (g : {g : E 3 → ℝ // ContDiff ℝ ∞ g}) :
      ‖smooth hb g‖ ^ 2 = h1NormSq Ω g.val := bundle_norm_sq (smooth_weak hb g.2)
  have h0 : (0 : ℝ) ∈ S := by
    refine ⟨fun _ => 0, ⟨contDiff_const, ?_⟩, by simp⟩
    simp [h1NormSq, partialDeriv]
  have upper : ∀ r ∈ S, r ≤ ‖y‖ := by
    rintro _ ⟨g, ⟨hg, h1⟩, rfl⟩
    let w := smooth hb ⟨g, hg⟩
    have hw : ‖w‖ ^ 2 ≤ 1 := (norm ⟨g, hg⟩).trans_le h1
    refine (eq ⟨g, hg⟩).symm.trans_le ?_
    exact (le_abs_self _).trans ((abs_real_inner_le_norm y w).trans
      (mul_le_of_le_one_right (norm_nonneg _) (by nlinarith)))
  have bb : BddAbove S := ⟨‖y‖, fun _ => upper _⟩
  refine le_antisymm (csSup_le ⟨0, h0⟩ upper) ?_
  by_cases hy : y = 0
  · change ‖y‖ ≤ sSup S
    rw [hy, norm_zero]
    exact le_csSup bb h0
  have aux : ⟪y, y⟫ ≤ ‖y‖ * sSup S := by
    refine hd.induction_on (p := fun v => ⟪y, v⟫ ≤ ‖v‖ * sSup S) y
      (isClosed_le (continuous_const.inner continuous_id) (continuous_norm.mul continuous_const)) ?_
    intro g
    let w := smooth hb g
    by_cases hw : w = 0
    · change ⟪y, w⟫ ≤ ‖w‖ * sSup S
      simp [hw]
    let b := ‖w‖⁻¹
    let k : {g : E 3 → ℝ // ContDiff ℝ ∞ g} := ⟨b • g.val, g.2.const_smul b⟩
    have hk : smooth hb k = b • w := by
      apply value_injective ho
      rw [map_smul]
      apply Lp.ext
      exact (rep k).trans ((Lp.coeFn_smul b (value Ω w)).trans ((rep g).const_smul b)).symm
    have h1 : h1NormSq Ω k.val ≤ 1 := by
      rw [← norm k, hk, norm_smul, Real.norm_of_nonneg (show 0 ≤ b from by unfold b; positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw), one_pow]
    have hle : ⟪y, smooth hb k⟫ ≤ sSup S :=
      le_csSup bb ⟨k.val, ⟨k.2, h1⟩, (eq k).symm⟩
    rw [hk, real_inner_smul_right] at hle
    exact (inv_mul_le_iff₀ (norm_pos_iff.2 hw)).1 hle
  rw [real_inner_self_eq_norm_sq, sq] at aux
  exact le_of_mul_le_mul_left aux (norm_pos_iff.2 hy)

/-- A pair of scalar graph elements whose squared norm is the sum of the squared component
norms. -/
abbrev Fields (Ω : Set (E 3)) := PiLp 2 (fun _ : Fin 2 => V Ω)

/-- Insert a scalar in component `i` of the two-field state, setting the other to zero. -/
def axis (i : Fin 2) : ℝ →L[ℝ] Split.Pair :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

/-- Combine the two values into the `L²` state of the stabilized step. -/
def inclusion (Ω : Set (E 3)) : Fields Ω →L[ℝ] Split.State (volume.restrict Ω) :=
  ∑ i : Fin 2, ((axis i).compLpL 2 (volume.restrict Ω)).comp
    ((value Ω).comp (PiLp.proj 2 _ i))

/-- Each state component agrees almost everywhere with the corresponding scalar value. -/
theorem inclusion_ae (v : Fields Ω) : ∀ᵐ x ∂volume.restrict Ω, ∀ i : Fin 2,
    inclusion Ω v x i = value Ω (v i) x := by
  let a := value Ω (v 0)
  let b := value Ω (v 1)
  rw [inclusion, Fin.sum_univ_two, add_apply]
  filter_upwards [Lp.coeFn_add ((axis 0).compLpL 2 _ a) ((axis 1).compLpL 2 _ b),
    (axis 0).coeFn_compLpL a, (axis 1).coeFn_compLpL b] with x hx ha hb
  change ∀ i : Fin 2, (((axis 0).compLpL 2 _ a + (axis 1).compLpL 2 _ b) x) i = _
  rw [hx, Pi.add_apply, ha, hb]
  intro i
  fin_cases i <;> simp [axis, a, b, EuclideanSpace.single]

open Metric TopologicalSpace
open scoped Distributions Convolution
open MathlibExt.Analysis.Distribution.TestFunctionPartitionOfUnityWanted

/-! ## Inward averages -/

private structure Patch (Ω : Set (E 3)) where
  U : Opens (E 3)
  a : E 3
  d : ℝ
  r : ℝ
  hd : 0 < d
  hr : 0 < r
  inside : ∀ x ∈ Ω ∩ U, ∀ v ∈ closedBall a d, ∀ t ∈ Icc 0 r, x - t • v ∈ Ω

private theorem patch_at (hΩ : IsBoundedC2Domain Ω) {z : E 3} (hz : z ∈ closure Ω) :
    ∃ P : Patch Ω, z ∈ P.U := by
  obtain ⟨-, -, g, hg, rfl, hreg⟩ := hΩ
  have hz' : g z ≤ 0 := closure_minimal (fun _ hx => le_of_lt hx)
    (isClosed_le hg.continuous continuous_const) hz
  obtain ⟨a, ha⟩ : ∃ a : E 3, g z = 0 → 0 < fderiv ℝ g z a := by
    by_cases h : g z = 0
    · obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero (hreg z h)
      rcases lt_or_gt_of_ne hv with hv | hv
      · exact ⟨-v, fun _ => by simpa using hv⟩
      · exact ⟨v, fun _ => hv⟩
    exact ⟨0, fun he => (h he).elim⟩
  let F (p : E 3 × E 3 × ℝ) := p.1 - p.2.2 • p.2.1
  have hc : Continuous F := by unfold F; fun_prop
  have hd : Continuous fun p => fderiv ℝ g (F p) p.2.1 :=
    ((hg.continuous_fderiv (by norm_num)).comp hc).clm_apply continuous_snd.fst
  have hn : {p | if g z = 0 then 0 < fderiv ℝ g (F p) p.2.1 else g (F p) < 0} ∈
      𝓝 (z, a, (0 : ℝ)) := by
    by_cases h : g z = 0
    · simp only [h, ↓reduceIte]
      exact (isOpen_lt continuous_const hd).mem_nhds (by simpa [F] using ha h)
    · simp only [h, ↓reduceIte]
      exact (isOpen_lt (hg.continuous.comp hc) continuous_const).mem_nhds
        (by simpa [F] using hz'.lt_of_ne h)
  obtain ⟨U, W, hu, hzu, how, haw, hsub⟩ := mem_nhds_prod_iff'.1 hn
  obtain ⟨A, hA, T, hT, hw⟩ := mem_nhds_prod_iff.1 (how.mem_nhds haw)
  obtain ⟨d, hd, hd'⟩ := nhds_basis_closedBall.mem_iff.1 hA
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.1 hT
  refine ⟨⟨⟨U, hu⟩, a, d, r, hd, hr, ?_⟩, hzu⟩
  rintro x ⟨hx, hxU⟩ v hv t ht
  have hi (s : ℝ) (hs : s ∈ Icc 0 r) := hsub (show (x, v, s) ∈ U ×ˢ W from
    ⟨hxU, hw ⟨hd' hv, hr' (by simpa [mem_closedBall, Real.norm_of_nonneg hs.1] using hs.2)⟩⟩)
  change g (x - t • v) < 0
  by_cases he : g z = 0
  · have hm : StrictAntiOn (fun s : ℝ => g (x - s • v)) (Icc 0 r) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hg.continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const))).continuousOn
      intro s hs
      have hv' : HasDerivAt (fun u : ℝ => x - u • v) (-v) s := by
        simpa using ((hasDerivAt_id' s).smul_const v).const_sub x
      have hg' := (hg.differentiable (by norm_num) (x - s • v)).hasFDerivAt
      change deriv (fun u : ℝ => g (x - u • v)) s < 0
      rw [show deriv (fun u : ℝ => g (x - u • v)) s = _ from
        (hg'.comp_hasDerivAt s hv').deriv, map_neg, neg_lt_zero]
      simpa only [mem_ofPred_eq, he, ↓reduceIte, F] using hi s (interior_subset hs)
    exact (hm.antitoneOn ⟨le_rfl, hr.le⟩ ht ht.1).trans_lt (by simpa using hx)
  · simpa only [mem_ofPred_eq, he, ↓reduceIte, F] using hi t ht

private theorem patches (hΩ : IsBoundedC2Domain Ω) :
    ∃ (I : Finset (closure Ω)) (P : I → Patch Ω) (φ : I → 𝓓(⊤, ℝ)),
      (∀ i, tsupport (φ i) ⊆ (P i).U) ∧ ∀ x ∈ Ω, ∑ i, φ i x = 1 := by
  choose P hp using fun z : closure Ω => patch_at hΩ z.property
  have hc := hΩ.2.1.isCompact_closure
  obtain ⟨I, hi⟩ := hc.elim_finite_subcover (fun z => (P z).U) (fun z => (P z).U.isOpen)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩)
  have hU : closure Ω ⊆ ⋃ i : I, ((P i.val).U : Set (E 3)) := by
    intro x hx
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.1 (hi hx)
    exact mem_iUnion.2 ⟨⟨z, hz⟩, h⟩
  obtain ⟨φ, -, hs, ht⟩ := testFunction_partitionOfUnity (U := fun i : I => (P i.val).U) hc hU
  exact ⟨I, fun i => P i.val, φ, hs, fun x hx => ht x (subset_closure hx)⟩

private structure Kernel where
  k : E 3 → ℝ
  diff : ContDiff ℝ ∞ k
  compact : HasCompactSupport k
  pos : ∀ x, 0 ≤ k x
  mass : ∫ x, k x = 1

private theorem Patch.kernels (P : Patch Ω) :
    ∃ K : ℕ → Kernel, (∀ n, ∀ x ∈ Ω ∩ P.U, ∀ y ∈ tsupport (K n).k, x - y ∈ Ω) ∧
      ∀ U ∈ 𝓝 (0 : E 3), ∀ᶠ n in atTop, tsupport (K n).k ⊆ U := by
  let t (n : ℕ) := P.r * (1 / ((n : ℝ) + 1))
  have ht (n : ℕ) : 0 < t n := mul_pos P.hr (by positivity)
  have ht' (n : ℕ) : t n ≤ P.r := mul_le_of_le_one_right P.hr.le
    ((div_le_iff₀ (by positivity : (0 : ℝ) < n + 1)).2 (by simp))
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa [t] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul P.r
  let B (n : ℕ) : ContDiffBump (t n • P.a) :=
    ⟨t n * P.d / 2, t n * P.d, half_pos (mul_pos (ht n) P.hd), half_lt_self (mul_pos (ht n) P.hd)⟩
  refine ⟨fun n => ⟨(B n).normed volume, (B n).contDiff_normed, (B n).hasCompactSupport_normed,
    (B n).nonneg_normed, (B n).integral_normed⟩, ?_, ?_⟩
  · intro n x hx y hy
    rw [ContDiffBump.tsupport_normed_eq] at hy
    have hv : (t n)⁻¹ • y ∈ closedBall P.a P.d := by
      rw [mem_closedBall, ← mul_le_mul_iff_right₀ (ht n)]
      have eq := dist_smul₀ (t n) ((t n)⁻¹ • y) P.a
      rw [smul_inv_smul₀ (ht n).ne', Real.norm_of_nonneg (ht n).le] at eq
      rw [← eq]
      exact mem_closedBall.1 hy
    simpa [smul_inv_smul₀ (ht n).ne'] using
      P.inside x hx _ hv (t n) ⟨(ht n).le, ht' n⟩
  · intro U hU
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.1 hU
    have lim : Tendsto (fun n => t n * (‖P.a‖ + P.d)) atTop (𝓝 0) := by
      simpa using ht0.mul_const (‖P.a‖ + P.d)
    filter_upwards [lim.eventually (gt_mem_nhds hε)] with n hn y hy
    rw [ContDiffBump.tsupport_normed_eq] at hy
    apply hs
    rw [mem_ball, dist_zero_right]
    refine (norm_le_of_mem_closedBall hy).trans_lt ?_
    simpa [B, norm_smul, Real.norm_of_nonneg (ht n).le, mul_add] using hn

private def average (K : Kernel) (f : H Ω) : E 3 → ℝ :=
  Ω.indicator (⇑f) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] K.k

private theorem zero_ext (ho : IsOpen Ω) (f : H Ω) : MemLp (Ω.indicator (⇑f)) 2 volume :=
  (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).2 (Lp.memLp f)

private theorem average_smooth (ho : IsOpen Ω) (K : Kernel) (f : H Ω) :
    ContDiff ℝ ∞ (average K f) :=
  K.compact.contDiff_convolution_right _ ((zero_ext ho f).locallyIntegrable (by norm_num)) K.diff

private theorem partial_average (ho : IsOpen Ω) (K : Kernel) (v : V Ω) (i : Fin 3)
    {x : E 3} (hx : ∀ y ∈ tsupport K.k, x - y ∈ Ω) :
    partialDeriv i (average K (value Ω v)) x = average K (grad Ω i v) x := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  let f := Ω.indicator (⇑(value Ω v))
  have hf : LocallyIntegrable f := (zero_ext ho _).locallyIntegrable (by norm_num)
  let φ (y : E 3) := K.k (x - y)
  have test : IsTestFunctionOn Ω φ := by
    refine ⟨K.diff.comp (contDiff_const.sub contDiff_id),
      K.compact.comp_homeomorph (Homeomorph.subLeft x), fun y hy => ?_⟩
    have hy' : x - y ∈ tsupport K.k :=
      tsupport_comp_subset_preimage K.k (continuous_const.sub continuous_id) hy
    simpa using hx _ hy'
  have deriv (y : E 3) : partialDeriv i φ y = -partialDeriv i K.k (x - y) := by
    have h := (K.diff.differentiable (by simp) (x - y)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
    change (fderiv ℝ (K.k ∘ fun z => x - z) y) _ = _
    rw [h.fderiv]
    simp [partialDeriv]
  have weak : IsWeakPartialDerivOn Ω i (value Ω v) (grad Ω i v) :=
    (((mem_iff (w := v.val) EventuallyEq.rfl (fun _ => EventuallyEq.rfl)).1 v.property).2 i).2
  have iden := weak φ test
  simp only [deriv, mul_neg, integral_neg, neg_inj] at iden
  have integr := (K.compact.fderiv ℝ).convolutionExists_right (L.precompR (E 3)) hf
    (K.diff.continuous_fderiv (by simp)) x
  unfold partialDeriv average
  rw [(K.compact.hasFDerivAt_convolution_right L hf (K.diff.of_le (by simp)) x).fderiv,
    convolution_def, ContinuousLinearMap.integral_apply integr, convolution_def]
  change (∫ y, Ω.indicator (⇑(value Ω v)) y * partialDeriv i K.k (x - y)) =
    ∫ y, Ω.indicator (⇑(grad Ω i v)) y * φ y
  rw [← integral_indicator (f := fun y => value Ω v y * partialDeriv i K.k (x - y))
    ho.measurableSet, ← integral_indicator (f := fun y => grad Ω i v y * φ y)
      ho.measurableSet] at iden
  simp only [indicator_mul_left] at iden
  exact iden

private theorem average_bound (ho : IsOpen Ω) (K : Kernel) (f : H Ω) {ε : ℝ}
    {D : Set (E 3)} (hD : D ⊆ Ω)
    (h : ∀ y ∈ tsupport K.k, ∫ x in D, (Ω.indicator (⇑f) (x - y) - f x) ^ 2 ≤ ε) :
    ∫ x in D, (average K f x - f x) ^ 2 ≤ ε := by
  let F := Ω.indicator (⇑f)
  let W (y x : E 3) := K.k y * (F (x - y) - f x) ^ 2
  have hn (y x) : 0 ≤ W y x := mul_nonneg (K.pos _) (sq_nonneg _)
  have hk := K.diff.continuous.integrable_of_hasCompactSupport (μ := volume) K.compact
  have hi (y) : Integrable (W y) (volume.restrict D) := by
    have hy := ((zero_ext ho f).comp_measurePreserving
      (measurePreserving_sub_right volume y)).restrict D
    have hx := (Lp.memLp f).mono_measure (Measure.restrict_mono_set _ hD)
    exact ((memLp_two_iff_integrable_sq (hy.sub hx).aestronglyMeasurable).1
      (hy.sub hx)).const_mul (K.k y)
  have hu (y) : ∫ x in D, W y x ≤ K.k y * ε := by
    unfold W
    rw [integral_const_mul]
    by_cases hy : y ∈ tsupport K.k
    · exact mul_le_mul_of_nonneg_left (h y hy) (K.pos y)
    simp [image_eq_zero_of_notMem_tsupport hy]
  have hm : Measurable (Function.uncurry W) := by
    have hf := (Lp.stronglyMeasurable f).measurable
    have hF : Measurable F := hf.indicator ho.measurableSet
    exact (K.diff.continuous.measurable.comp measurable_fst).mul
      (((hF.comp (measurable_snd.sub measurable_fst)).sub (hf.comp measurable_snd)).pow_const 2)
  have hW : Integrable (Function.uncurry W) (volume.prod (volume.restrict D)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).2 ⟨ae_of_all _ hi, ?_⟩
    refine (hk.mul_const ε).mono'
      hm.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with y
    simp only [Function.uncurry_apply_pair, Real.norm_of_nonneg (hn y _)]
    rw [Real.norm_of_nonneg (integral_nonneg (hn y))]
    exact hu y
  calc
    _ ≤ ∫ x in D, ∫ y, W y x := by
      apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hW.integral_prod_right
      filter_upwards [hW.prod_left_ae] with x hx
      let a := average K f x - f x
      let G (y : E 3) := F (x - y) * K.k y
      have hG : Integrable G := by
        have hh : Integrable (fun z => F z * K.k (x - z)) :=
          K.compact.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ)
            ((zero_ext ho f).locallyIntegrable (by norm_num)) K.diff.continuous x
        simpa [G] using hh.comp_sub_left x
      have eq : ∫ y, G y = average K f x := by
        rw [← integral_sub_left_eq_self G volume x]
        simp [G, F, average, convolution_def]
      have hb := ((hG.sub (hk.mul_const (f x))).const_mul (2 * a)).sub (hk.mul_const (a ^ 2))
      have hle := integral_mono hb hx (fun y => by
        change 2 * a * (F (x - y) * K.k y - K.k y * f x) - K.k y * a ^ 2 ≤
          K.k y * (F (x - y) - f x) ^ 2
        nlinarith only [mul_nonneg (K.pos y) (sq_nonneg (F (x - y) - f x - a))])
      simp only [Pi.sub_apply] at hle
      have hsub : Integrable (fun y => G y - K.k y * f x) := hG.sub (hk.mul_const (f x))
      rw [integral_sub (hsub.const_mul (2 * a)) (hk.mul_const (a ^ 2)),
        integral_const_mul, integral_sub hG (hk.mul_const _), eq, integral_mul_const,
        integral_mul_const, K.mass] at hle
      dsimp [a, Function.uncurry] at hle
      exact le_trans (by ring_nf; exact le_rfl) hle
    _ = ∫ y, ∫ x in D, W y x := (integral_integral_swap hW).symm
    _ ≤ ∫ y, K.k y * ε := integral_mono hW.integral_prod_left (hk.mul_const _) hu
    _ = ε := by rw [integral_mul_const, K.mass, one_mul]

private theorem average_limit (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (f : H Ω)
    {K : ℕ → Kernel} (hs : ∀ U ∈ 𝓝 (0 : E 3), ∀ᶠ n in atTop, tsupport (K n).k ⊆ U) :
    Tendsto (fun n => (continuous_l2 hb (average_smooth ho (K n) f).continuous).toLp _)
      atTop (𝓝 f) := by
  let F := Ω.indicator (⇑f)
  have hf : MemLp F 2 volume := zero_ext ho f
  let u := hf.toLp F
  let T (y : E 3) := Lp.compMeasurePreserving _ (measurePreserving_sub_right volume y) u
  let tr : E 3 → C(E 3, E 3) := fun y => ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have ht : Continuous tr := ContinuousMap.continuous_of_continuous_uncurry tr
    (continuous_snd.sub continuous_fst)
  have hc : Continuous T := (continuous_const (y := u)).compMeasurePreservingLp ht
    (fun y => measurePreserving_sub_right volume y) (by simp)
  have hT (y : E 3) : ⇑(T y) =ᵐ[volume] fun x => F (x - y) := by
    have mp := measurePreserving_sub_right (volume : Measure (E 3)) y
    exact (Lp.coeFn_compMeasurePreserving u mp).trans
      (mp.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp)
  have h0 : T 0 = u := Lp.ext ((hT 0).trans (by simpa [u] using hf.coeFn_toLp.symm))
  have hbnd (y : E 3) : (∫ x in Ω, (F (x - y) - f x) ^ 2) ≤ ‖T y - u‖ ^ 2 := by
    have hh : ⇑(T y - u) =ᵐ[volume] fun x => F (x - y) - F x :=
      (Lp.coeFn_sub _ _).trans ((hT y).sub hf.coeFn_toLp)
    have hh' := (Lp.memLp _).ae_eq hh
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc
      _ = ∫ x in Ω, (F (x - y) - F x) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
        rw [show F x = f x from indicator_of_mem hx _]
      _ ≤ ∫ x, (F (x - y) - F x) ^ 2 := setIntegral_le_integral
        ((memLp_two_iff_integrable_sq hh'.aestronglyMeasurable).1 hh')
        (ae_of_all _ fun _ => sq_nonneg _)
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hh] with x hx
        rw [Real.inner_apply, hx, sq]
  apply Metric.tendsto_nhds.2
  intro ε he
  have hU : {y | ‖T y - u‖ < ε / 2} ∈ 𝓝 (0 : E 3) :=
    (isOpen_lt (hc.sub continuous_const).norm continuous_const).mem_nhds
      (by change ‖T 0 - u‖ < ε / 2; rw [h0, sub_self, norm_zero]; exact half_pos he)
  filter_upwards [hs _ hU] with n hn
  have e := average_bound ho (K n) f (D := Ω) Subset.rfl (ε := (ε / 2) ^ 2)
    (fun y hy => (hbnd y).trans (pow_le_pow_left₀ (norm_nonneg _) (le_of_lt (hn hy)) 2))
  let a := (continuous_l2 hb (average_smooth ho (K n) f).continuous).toLp _
  have ha : ⇑(a - f) =ᵐ[volume.restrict Ω] fun x => average (K n) f x - f x :=
    (Lp.coeFn_sub a f).trans (EventuallyEq.sub (MemLp.coeFn_toLp _) EventuallyEq.rfl)
  change dist a f < ε
  rw [dist_eq_norm]
  have hv : ‖a - f‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, pairing ha ha]
    simpa only [sq] using e
  nlinarith

private def weight {b : E 3 → ℝ} (h : MemLp b ⊤ (volume.restrict Ω)) : H Ω →L[ℝ] H Ω :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL _ ⊤ 2 2 (h.toLp _)

private theorem weight_ae {b : E 3 → ℝ} (h : MemLp b ⊤ (volume.restrict Ω)) (u : H Ω) :
    ⇑(weight h u) =ᵐ[volume.restrict Ω] fun x => b x * u x := by
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (h.toLp _) u).trans ?_
  filter_upwards [h.coeFn_toLp] with x hx
  rw [hx]; rfl

private theorem sum_limit {ι : Type} [Fintype ι] (ho : IsOpen Ω)
    {b : ι → E 3 → ℝ} (h : ∀ i, MemLp (b i) ⊤ (volume.restrict Ω))
    {c : ℝ} (he : ∀ x ∈ Ω, ∑ i, b i x = c) {f : ι → ℕ → H Ω} {u : H Ω}
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 u)) :
    Tendsto (fun n => ∑ i, weight (h i) (f i n)) atTop (𝓝 (c • u)) := by
  have eq : (∑ i, weight (h i) u) = c • u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => weight (h i) u),
      Lp.coeFn_smul c u, ae_all_iff.2 (fun i => weight_ae (h i) u),
      ae_restrict_mem ho.measurableSet]
      with x hx hy hz hxΩ
    rw [hx, hy, Finset.sum_apply]
    simp only [hz, ← Finset.sum_mul, he x hxΩ, Pi.smul_apply, smul_eq_mul]
  rw [← eq]
  exact tendsto_finsetSum _ fun i _ => ((weight (h i)).continuous.tendsto _).comp (hf i)

private theorem patch_product (ho : IsOpen Ω) (K : Kernel) (v : V Ω) (j : Fin 3)
    (φ : 𝓓(⊤, ℝ)) (x : E 3) (hx : x ∈ tsupport φ → ∀ y ∈ tsupport K.k, x - y ∈ Ω) :
    φ x * average K (grad Ω j v) x + partialDeriv j φ x * average K (value Ω v) x =
      partialDeriv j (fun y => φ y * average K (value Ω v) y) x := by
  let F := average K (value Ω v)
  have hf := average_smooth ho K (value Ω v)
  have eq : φ x * average K (grad Ω j v) x = φ x * partialDeriv j F x := by
    by_cases he : x ∈ tsupport φ
    · exact congrArg (φ x * ·) (partial_average ho K v j (hx he)).symm
    simp [image_eq_zero_of_notMem_tsupport he]
  rw [eq, mul_comm (partialDeriv j φ x)]
  change _ = fderiv ℝ (fun y => φ y * F y) x (EuclideanSpace.single j 1)
  rw [fderiv_fun_mul (φ.contDiff.differentiable (by simp) x) (hf.differentiable (by simp) x)]
  rfl

/-- Smooth restrictions are dense in the weak-gradient graph on a bounded connected
regular `C²` sublevel set. -/
theorem dense (hΩ : IsBoundedC2Domain Ω) : DenseRange (smooth hΩ.2.1) := by
  classical
  intro v
  have ho := (domain hΩ).1
  have hb := hΩ.2.1
  obtain ⟨I, P, φ, hs, he⟩ := patches hΩ
  choose K hin hlim using fun i => (P i).kernels
  let F (i : I) (n : ℕ) := average (K i n) (value Ω v)
  let f (n : ℕ) (x : E 3) := ∑ i : I, φ i x * F i n x
  have hF (i n) : ContDiff ℝ ∞ (F i n) := average_smooth ho _ _
  have hf (n) : ContDiff ℝ ∞ (f n) :=
    ContDiff.sum fun i _ => (φ i).contDiff.mul (hF i n)
  let w (n) := smooth hb ⟨f n, hf n⟩
  have hm (i : I) : MemLp (φ i) ⊤ (volume.restrict Ω) :=
    (φ i).contDiff.continuous.memLp_of_hasCompactSupport (φ i).hasCompactSupport
  let A (u : H Ω) (i : I) (n : ℕ) :=
    (continuous_l2 hb (average_smooth ho (K i n) u).continuous).toLp _
  have ha (u : H Ω) (i : I) : Tendsto (A u i) atTop (𝓝 u) := average_limit ho hb u (hlim i)
  have rep (u : H Ω) (i : I) (n : ℕ) :
      ⇑(A u i n) =ᵐ[volume.restrict Ω] average (K i n) u := MemLp.coeFn_toLp _
  have ht (u : H Ω) : Tendsto (fun n => ∑ i, weight (hm i) (A u i n)) atTop (𝓝 u) := by
    simpa only [one_smul] using sum_limit ho hm he (ha u)
  have hv : Tendsto (fun n => value Ω (w n)) atTop (𝓝 (value Ω v)) := by
    refine (ht (value Ω v)).congr fun n => ?_
    apply Lp.ext
    refine (Lp.coeFn_finsetSum _ _).trans (EventuallyEq.trans ?_
      (smooth_weak hb (hf n)).1.coeFn_toLp.symm)
    filter_upwards [ae_all_iff.2 (fun i => weight_ae (hm i) (A (value Ω v) i n)),
      ae_all_iff.2 (fun i => rep (value Ω v) i n)] with x hx hy
    rw [Finset.sum_apply]
    simp only [hx, hy, f, F]
  have hd (j) : Tendsto (fun n => grad Ω j (w n)) atTop (𝓝 (grad Ω j v)) := by
    have hm' (i : I) : MemLp (partialDeriv j (φ i)) ⊤ (volume.restrict Ω) :=
      (partial_cont (φ i).contDiff j).memLp_of_hasCompactSupport
        (partial_compact (φ i).hasCompactSupport j)
    have he' (x) (hx : x ∈ Ω) : ∑ i, partialDeriv j (φ i) x = 0 := by
      have eq : (fun y => ∑ i : I, φ i y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        (ho.eventually_mem hx).mono he
      have e := eq.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_fun_sum (fun i _ => (φ i).contDiff.differentiable (by simp) x),
        fderiv_const_apply] at e
      unfold partialDeriv
      rw [← sum_apply, e]; rfl
    have ht' := (ht (grad Ω j v)).add (sum_limit ho hm' he' (ha (value Ω v)))
    rw [zero_smul, add_zero] at ht'
    refine ht'.congr fun n => ?_
    let G (i : I) := weight (hm i) (A (grad Ω j v) i n)
    let B (i : I) := weight (hm' i) (A (value Ω v) i n)
    apply Lp.ext
    refine (Lp.coeFn_add (∑ i, G i) (∑ i, B i)).trans (EventuallyEq.trans ?_
      ((smooth_weak hb (hf n)).2 j).1.coeFn_toLp.symm)
    filter_upwards [Lp.coeFn_finsetSum Finset.univ G, Lp.coeFn_finsetSum Finset.univ B,
      ae_all_iff.2 (fun i => weight_ae (hm i) (A (grad Ω j v) i n)),
      ae_all_iff.2 (fun i => weight_ae (hm' i) (A (value Ω v) i n)),
      ae_all_iff.2 (fun i => rep (grad Ω j v) i n), ae_all_iff.2 (fun i => rep (value Ω v) i n),
      ae_restrict_mem ho.measurableSet] with x hG hB h₁ h₂ h₃ h₄ hx
    rw [Pi.add_apply, hG, hB, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_add_distrib]
    change _ = fderiv ℝ (fun y => ∑ i : I, φ i y * F i n y) x (EuclideanSpace.single j 1)
    rw [fderiv_fun_sum (fun i _ => ((φ i).contDiff.mul (hF i n)).differentiable (by simp) x),
      sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [G, B]
    rw [h₁, h₂, h₃, h₄]
    exact patch_product ho (K i n) v j (φ i) x fun h => hin i n x ⟨hx, hs i h⟩
  have hw : Tendsto w atTop (𝓝 v) := by
    apply tendsto_subtype_rng.2
    have hslots : Tendsto (fun n => (w n).val.ofLp) atTop (𝓝 v.val.ofLp) := by
      apply tendsto_pi_nhds.2
      rintro (_ | i)
      · exact hv
      · exact hd i
    exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hslots
  exact mem_closure_of_tendsto hw (Eventually.of_forall fun n => ⟨⟨f n, hf n⟩, rfl⟩)

/-! ## A quantitative approximation estimate -/

/-- Squared gradient seminorm: only the three derivative slots contribute. -/
def dirichlet (v : V Ω) : ℝ := ∑ i, ‖grad Ω i v‖ ^ 2

private theorem line_bound {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) (x y : E 3) :
    (f (x - y) - f x) ^ 2 ≤ ∫ t in Icc (0 : ℝ) 1, ‖fderiv ℝ f (x - t • y)‖ ^ 2 * ‖y‖ ^ 2 := by
  let g (t : ℝ) := fderiv ℝ f (x - t • y) (-y)
  have hg : Continuous g := ((hf.continuous_fderiv (by simp)).comp
    (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => f (x - s • y)) (g t) t := by
    have hy : HasDerivAt (fun s : ℝ => x - s • y) (-y) t := by
      simpa using ((hasDerivAt_id' t).smul_const y).const_sub x
    exact (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hy
  let a := f (x - y) - f x
  have h : ∫ t in Icc (0 : ℝ) 1, g t = a := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hg.intervalIntegrable _ _)]
    simp [a]
  have h1 : IntegrableOn (fun t => 2 * a * g t - a ^ 2) (Icc (0 : ℝ) 1) :=
    (show Continuous (fun t => 2 * a * g t - a ^ 2) by fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc
  have h2 : IntegrableOn (fun t : ℝ => ‖fderiv ℝ f (x - t • y)‖ ^ 2 * ‖y‖ ^ 2) (Icc 0 1) := by
    have hc := hf.continuous_fderiv (by simp)
    exact (show Continuous (fun t : ℝ => ‖fderiv ℝ f (x - t • y)‖ ^ 2 * ‖y‖ ^ 2) by
      fun_prop).continuousOn.integrableOn_compact isCompact_Icc
  have he := integral_mono h1 h2 (fun t => by
    have hb : ‖g t‖ ≤ ‖fderiv ℝ f (x - t • y)‖ * ‖y‖ := by
      simpa [g] using (fderiv ℝ f (x - t • y)).le_opNorm (-y)
    have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow] at hh
    change 2 * a * g t - a ^ 2 ≤ _
    nlinarith only [hh, sq_nonneg (a - g t)])
  have hi := hg.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := 0) (b := 1))
  rw [integral_sub (hi.const_mul (2 * a)) (integrableOn_const (by simp)), integral_const_mul,
    h, setIntegral_const, Real.volume_real_Icc] at he
  change a ^ 2 ≤ _
  convert he using 1
  simp; ring

private theorem translated_integral {D : Set (E 3)} {y : E 3} (hy : ∀ x ∈ D, x - y ∈ Ω)
    {g : E 3 → ℝ} (hg : IntegrableOn g Ω) (hp : ∀ x, 0 ≤ g x) :
    (∫ x in D, g (x - y)) ≤ ∫ x in Ω, g x := by
  have mp := measurePreserving_sub_right (volume : Measure (E 3)) y
  have emb := (Homeomorph.subRight y).measurableEmbedding
  rw [← mp.setIntegral_preimage_emb emb g Ω]
  exact setIntegral_mono_set ((mp.integrableOn_comp_preimage emb).2 hg)
    (ae_of_all _ fun _ => hp _) (ae_of_all _ fun x hx => hy x hx)

private theorem smooth_segment {D : Set (E 3)} (hb : Bornology.IsBounded Ω) (hd : D ⊆ Ω)
    {y : E 3} (hy : ∀ x ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, x - t • y ∈ Ω)
    {f : E 3 → ℝ} (hf : ContDiff ℝ ∞ f) :
    (∫ x in D, (f (x - y) - f x) ^ 2) ≤ ‖y‖ ^ 2 * dirichlet (smooth hb ⟨f, hf⟩) := by
  let g (x : E 3) := ‖fderiv ℝ f x‖ ^ 2
  have hg : Continuous g := (hf.continuous_fderiv (by simp)).norm.pow 2
  have hgi : IntegrableOn g Ω :=
    (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have eq : ∫ x in Ω, g x = dirichlet (smooth hb ⟨f, hf⟩) := by
    have hg' (x : E 3) : g x = ∑ i, partialDeriv i f x ^ 2 := by
      have e := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left
        ((InnerProductSpace.toDual ℝ (E 3)).symm (fderiv ℝ f x))
      simpa only [g, partialDeriv, InnerProductSpace.toDual_symm_apply,
        EuclideanSpace.basisFun_apply, LinearIsometryEquiv.norm_map] using e.symm
    have hint (i : Fin 3) := (smooth_weak hb hf).2 i |>.1
    simp_rw [hg']
    rw [integral_finsetSum _ fun i _ =>
      (memLp_two_iff_integrable_sq (hint i).aestronglyMeasurable).1 (hint i)]
    apply Finset.sum_congr rfl
    intro i _
    change _ = ‖(hint i).toLp _‖ ^ 2
    rw [← real_inner_self_eq_norm_sq, pairing (hint i).coeFn_toLp (hint i).coeFn_toLp]
    simp only [sq]
  let G (x : E 3) (t : ℝ) := g (x - t • y) * ‖y‖ ^ 2
  have hG : Integrable (Function.uncurry G)
      ((volume.restrict D).prod (volume.restrict (Icc 0 1))) := by
    have hc : Continuous (Function.uncurry G) := by unfold Function.uncurry G; fun_prop
    rw [Measure.prod_restrict]
    exact (hc.continuousOn.integrableOn_compact
      (hb.isCompact_closure.prod isCompact_Icc)).mono_set
      (prod_mono (hd.trans subset_closure) Subset.rfl)
  calc
    _ ≤ ∫ x in D, ∫ t in Icc (0 : ℝ) 1, G x t :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hG.integral_prod_left
        (ae_of_all _ fun x => line_bound hf x y)
    _ = ∫ t in Icc (0 : ℝ) 1, ∫ x in D, G x t := integral_integral_swap hG
    _ ≤ ∫ _t in Icc (0 : ℝ) 1, ‖y‖ ^ 2 * dirichlet (smooth hb ⟨f, hf⟩) := by
      refine setIntegral_mono_on hG.integral_prod_right (integrableOn_const (by simp))
        measurableSet_Icc fun t ht => ?_
      unfold G
      rw [integral_mul_const, mul_comm, ← eq]
      exact mul_le_mul_of_nonneg_left (translated_integral (fun x hx => hy x hx t ht) hgi
        (fun _ => sq_nonneg _)) (sq_nonneg _)
    _ = _ := by simp [Real.volume_real_Icc]

private theorem segment {D : Set (E 3)} (hΩ : IsBoundedC2Domain Ω) (hd : D ⊆ Ω)
    {y : E 3} (hy : ∀ x ∈ D, ∀ t ∈ Icc (0 : ℝ) 1, x - t • y ∈ Ω) (v : V Ω) :
    (∫ x in D, (Ω.indicator (⇑(value Ω v)) (x - y) - value Ω v x) ^ 2) ≤
      ‖y‖ ^ 2 * dirichlet v := by
  have ho := (domain hΩ).1
  have hy' (x) (hx : x ∈ D) : x - y ∈ Ω := by simpa using hy x hx 1 ⟨zero_le_one, le_rfl⟩
  have trans (a : E 3) (ha : ∀ x ∈ D, x - a ∈ Ω) :
      ∃ L : H Ω →L[ℝ] H D, ∀ (u : H Ω) (f : E 3 → ℝ), ⇑u =ᵐ[volume.restrict Ω] f →
        ⇑(L u) =ᵐ[volume.restrict D] fun x => f (x - a) := by
    have mp := (measurePreserving_sub_right (volume : Measure (E 3)) a).restrict_preimage_emb
      (Homeomorph.subRight a).measurableEmbedding Ω
    have hl : volume.restrict D ≤ volume.restrict ((fun x => x - a) ⁻¹' Ω) :=
      Measure.restrict_mono_set _ fun x hx => ha x hx
    have hl' : volume.restrict D ≤ (1 : ENNReal) • volume.restrict ((fun x => x - a) ⁻¹' Ω) :=
      by simpa only [one_smul] using hl
    refine ⟨(Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hl').comp
      (Lp.compMeasurePreservingₗᵢ ℝ _ mp).toContinuousLinearMap, fun u f hu => ?_⟩
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hl'
      (Lp.compMeasurePreserving _ mp u)).trans
      (ae_mono hl ((Lp.coeFn_compMeasurePreserving u mp).trans
        (mp.quasiMeasurePreserving.ae_eq_comp hu)))
  obtain ⟨T, hT⟩ := trans y hy'
  obtain ⟨R, hR⟩ := trans 0 (fun x hx => by simpa using hd hx)
  have he (u : H Ω) (f : E 3 → ℝ) (hf : ⇑u =ᵐ[volume.restrict Ω] f) :
      ‖T u - R u‖ ^ 2 = ∫ x in D, (f (x - y) - f x) ^ 2 := by
    have h : ⇑(T u - R u) =ᵐ[volume.restrict D] fun x => f (x - y) - f x :=
      (Lp.coeFn_sub _ _).trans ((hT u f hf).sub (by simpa using hR u f hf))
    rw [← real_inner_self_eq_norm_sq, pairing h h]
    simp only [sq]
  have ind : ‖T (value Ω v) - R (value Ω v)‖ ^ 2 ≤ ‖y‖ ^ 2 * dirichlet v := by
    refine (dense hΩ).induction_on (p := fun w =>
      ‖T (value Ω w) - R (value Ω w)‖ ^ 2 ≤ ‖y‖ ^ 2 * dirichlet w) v
        (isClosed_le (by fun_prop) (by unfold dirichlet; fun_prop)) fun f => ?_
    exact (he (value Ω (smooth hΩ.2.1 f)) f.val (smooth_weak hΩ.2.1 f.2).1.coeFn_toLp).trans_le
      (smooth_segment hΩ.2.1 hd hy f.2)
  have hrep : ⇑(value Ω v) =ᵐ[volume.restrict Ω] Ω.indicator (⇑(value Ω v)) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx using (indicator_of_mem hx _).symm
  rw [he _ _ hrep] at ind
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ind
  filter_upwards [ae_mono (Measure.restrict_mono_set volume hd) hrep] with x hx
  rw [← hx]

private theorem Patch.scaled (P : Patch Ω) :
    ∃ C > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, ∃ K : Kernel,
      (∀ y, K.k y ≤ C / t ^ 3) ∧ ∀ y ∈ tsupport K.k, ‖y‖ ^ 2 ≤ C * t ^ 2 ∧
        ∀ x ∈ Ω ∩ P.U, ∀ s ∈ Icc (0 : ℝ) 1, x - s • y ∈ Ω := by
  let M := 1 / volume.real (closedBall (0 : E 3) (P.r * P.d / 2))
  let N := (P.r * (‖P.a‖ + P.d)) ^ 2
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M + N + 1, by unfold N; positivity, fun t ht => ?_⟩
  let b := t * P.r
  have hb : 0 < b := mul_pos ht.1 P.hr
  let B : ContDiffBump (b • P.a) :=
    ⟨b * P.d / 2, b * P.d, half_pos (mul_pos hb P.hd), half_lt_self (mul_pos hb P.hd)⟩
  refine ⟨⟨B.normed volume, B.contDiff_normed, B.hasCompactSupport_normed, B.nonneg_normed,
    B.integral_normed⟩, fun y => ?_, fun y hy => ?_⟩
  · have hd := P.hd
    have hr := P.hr
    have ht' := ht.1
    have hm : volume.real (closedBall (b • P.a) B.rIn) =
        t ^ 3 * volume.real (closedBall (0 : E 3) (P.r * P.d / 2)) := by
      rw [Measure.addHaar_real_closedBall volume _ B.rIn_pos.le,
        Measure.addHaar_real_closedBall volume _ (by positivity)]
      simp only [B, b, finrank_euclideanSpace, Fintype.card_fin]
      ring
    refine (B.normed_le_div_measure_closedBall_rIn volume y).trans ?_
    rw [hm, mul_comm (t ^ 3), ← div_div]
    exact div_le_div_of_nonneg_right (show M ≤ M + N + 1 by unfold N; nlinarith) (by positivity)
  · rw [ContDiffBump.tsupport_normed_eq] at hy
    constructor
    · have hle : ‖y‖ ≤ t * (P.r * (‖P.a‖ + P.d)) := by
        apply (norm_le_of_mem_closedBall hy).trans
        rw [norm_smul, Real.norm_of_nonneg hb.le]
        dsimp [B, b]
        exact le_of_eq (by ring)
      refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
      rw [mul_pow, mul_comm]
      exact mul_le_mul_of_nonneg_right (show N ≤ M + N + 1 by linarith) (sq_nonneg _)
    · intro x hx s hs
      have hv : b⁻¹ • y ∈ closedBall P.a P.d := by
        rw [mem_closedBall, ← mul_le_mul_iff_right₀ hb]
        have eq := dist_smul₀ b (b⁻¹ • y) P.a
        rw [smul_inv_smul₀ hb.ne', Real.norm_of_nonneg hb.le] at eq
        rw [← eq]
        exact mem_closedBall.1 hy
      have hsb : s * b ≤ P.r := (mul_le_of_le_one_left hb.le hs.2).trans
        (mul_le_of_le_one_left P.hr.le ht.2)
      simpa only [mul_smul, smul_inv_smul₀ hb.ne'] using
        P.inside x hx _ hv _ ⟨mul_nonneg hs.1 hb.le, hsb⟩

private theorem samples (hb : Bornology.IsBounded Ω) (ho : IsOpen Ω) (K : Kernel)
    {M : ℝ} (hm : ∀ y, K.k y ≤ M) :
    ∃ S : Set (H Ω), IsCompact S ∧
      (∀ g ∈ S, ∃ ζ : E 3 → ℝ, ContDiff ℝ ∞ ζ ∧ ⇑g =ᵐ[volume.restrict Ω] ζ ∧ ∀ y, |ζ y| ≤ M) ∧
      ∀ x ∈ Ω, ∃ g ∈ S, ∀ f : H Ω, average K f x = ⟪f, g⟫ := by
  let k (z : E 3) := K.k (-z)
  have hk : MemLp k 2 volume :=
    (K.diff.continuous.comp continuous_neg).memLp_of_hasCompactSupport
      (K.compact.comp_homeomorph (Homeomorph.neg _))
  let u := hk.toLp k
  let T (x : E 3) := Lp.compMeasurePreserving _ (measurePreserving_sub_right volume x) u
  let tr : E 3 → C(E 3, E 3) := fun x => ⟨fun y => y - x, continuous_id.sub continuous_const⟩
  have ht : Continuous tr := ContinuousMap.continuous_of_continuous_uncurry tr
    (continuous_snd.sub continuous_fst)
  have hc : Continuous T := (continuous_const (y := u)).compMeasurePreservingLp ht
    (fun x => measurePreserving_sub_right volume x) (by simp)
  have hl : volume.restrict Ω ≤ (1 : ENNReal) • (volume : Measure (E 3)) := by
    rw [one_smul]; exact Measure.restrict_le_self
  let R : Lp ℝ 2 (volume : Measure (E 3)) →L[ℝ] H Ω :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hl
  have rep (x : E 3) : ⇑(R (T x)) =ᵐ[volume.restrict Ω] fun y => K.k (x - y) := by
    have mp := measurePreserving_sub_right (volume : Measure (E 3)) x
    refine (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hl (T x)).trans ?_
    apply ae_mono Measure.restrict_le_self
    change ⇑(T x) =ᵐ[volume] fun y => K.k (x - y)
    refine (Lp.coeFn_compMeasurePreserving u mp).trans ?_
    refine (mp.quasiMeasurePreserving.ae_eq_comp hk.coeFn_toLp).trans ?_
    exact ae_of_all _ fun y => by simp [k]
  refine ⟨(R ∘ T) '' closure Ω, hb.isCompact_closure.image (R.continuous.comp hc), ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact ⟨fun y => K.k (x - y), K.diff.comp (contDiff_const.sub contDiff_id), rep x,
      fun y => (abs_of_nonneg (K.pos _)).trans_le (hm _)⟩
  · intro x hx
    refine ⟨R (T x), ⟨x, subset_closure hx, rfl⟩, fun f => ?_⟩
    rw [pairing (u := ⇑f) EventuallyEq.rfl (rep x), ← integral_indicator ho.measurableSet]
    simp only [indicator_mul_left]
    rfl

private theorem patch_bound (hΩ : IsBoundedC2Domain Ω) (P : Patch Ω) :
    ∃ C > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, ∃ S : Set (H Ω), IsCompact S ∧
      (∀ g ∈ S, ∃ ζ : E 3 → ℝ, ContDiff ℝ ∞ ζ ∧ ⇑g =ᵐ[volume.restrict Ω] ζ ∧
        ∀ y, |ζ y| ≤ C / t ^ 3) ∧
      ∀ (v : V Ω) (B : ℝ), 0 ≤ B → (∀ g ∈ S, |⟪value Ω v, g⟫| ≤ B) →
        ∫ x in Ω ∩ P.U, (value Ω v x) ^ 2 ≤
          C * t ^ 2 * dirichlet v + 2 * B * ∫ x in Ω, |value Ω v x| := by
  obtain ⟨C, hc, hk⟩ := P.scaled
  have ho := (domain hΩ).1
  have : IsFiniteMeasure (volume.restrict Ω) := (domain hΩ).2.1
  refine ⟨C, hc, fun t ht => ?_⟩
  obtain ⟨K, hm, hs⟩ := hk t ht
  obtain ⟨S, hS, hr, he⟩ := samples hΩ.2.1 ho K hm
  refine ⟨S, hS, hr, fun v B hB h => ?_⟩
  let f := value Ω v
  let D := Ω ∩ (P.U : Set (E 3))
  have hd : D ⊆ Ω := inter_subset_left
  have hg : 0 ≤ dirichlet v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA := average_bound ho K f (D := D) hd (ε := C * t ^ 2 * dirichlet v) fun y hy =>
    (segment hΩ hd (hs y hy).2 v).trans (mul_le_mul_of_nonneg_right (hs y hy).1 hg)
  have ha := continuous_l2 hΩ.2.1 (average_smooth ho K f).continuous
  have hi : IntegrableOn (fun x => (average K f x - f x) ^ 2) D :=
    ((memLp_two_iff_integrable_sq (ha.sub (Lp.memLp f)).aestronglyMeasurable).1
      (ha.sub (Lp.memLp f))).mono_measure (Measure.restrict_mono_set _ hd)
  have hf : IntegrableOn (fun x => |f x|) Ω := ((Lp.memLp f).integrable (by norm_num)).abs
  calc
    _ ≤ ∫ x in D, ((average K f x - f x) ^ 2 + 2 * B * |f x|) := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
        (hi.add ((hf.mono_set hd).const_mul _)) ?_
      filter_upwards [ae_restrict_mem (ho.inter P.U.isOpen).measurableSet] with x hx
      obtain ⟨g, hg, hfg⟩ := he x hx.1
      have hb : |average K f x| ≤ B := (hfg f ▸ h g hg)
      have hle : average K f x * f x ≤ B * |f x| := by
        apply (le_abs_self _).trans
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
      change f x ^ 2 ≤ (average K f x - f x) ^ 2 + 2 * B * |f x|
      nlinarith only [hle, sq_nonneg (average K f x)]
    _ ≤ _ := by
      rw [integral_add hi ((hf.mono_set hd).const_mul (2 * B)), integral_const_mul]
      exact add_le_add hA (mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hf (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ hd))
        (by positivity))

/-- On a bounded connected regular `C²` sublevel set, at every scale `0 < t ≤ 1` a
compact family of smooth tests bounded by `C / t³` controls the squared `L²` norm.
The error is at most `C t²` times the squared gradient seminorm, and the test bound
`B ≥ 0` enters multiplied by `C` times the `L¹` norm. -/
theorem sampling (hΩ : IsBoundedC2Domain Ω) :
    ∃ C > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, ∃ S : Set (H Ω), IsCompact S ∧
      (∀ g ∈ S, ∃ ζ : E 3 → ℝ, ContDiff ℝ ∞ ζ ∧ ⇑g =ᵐ[volume.restrict Ω] ζ ∧
        ∀ y, |ζ y| ≤ C / t ^ 3) ∧
      ∀ (v : V Ω) (B : ℝ), 0 ≤ B → (∀ g ∈ S, |⟪value Ω v, g⟫| ≤ B) →
        ‖value Ω v‖ ^ 2 ≤ C * (t ^ 2 * dirichlet v + B * ∫ x in Ω, |value Ω v x|) := by
  classical
  obtain ⟨I, P, φ, hs, he⟩ := patches hΩ
  let D (i : I) := Ω ∩ ((P i).U : Set (E 3))
  have hcov : Ω ⊆ ⋃ i, D i := by
    intro x hx
    by_contra hn
    have hz (i : I) : φ i x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      hn (mem_iUnion.2 ⟨i, hx, hs i h⟩)
    simpa [hz] using he x hx
  choose c hc hk using fun i => patch_bound hΩ (P i)
  let C := (∑ i, (c i + 2)) + 1
  have hp (i : I) : 0 ≤ c i + 2 := by linarith [hc i]
  have hp' := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hp i)
  refine ⟨C, by unfold C; linarith, fun t ht => ?_⟩
  choose S hS hr h using fun i => hk i t ht
  refine ⟨⋃ i, S i, isCompact_iUnion hS, ?_, ?_⟩
  · intro g hg
    obtain ⟨i, hi⟩ := mem_iUnion.1 hg
    obtain ⟨ζ, hζ, hgζ, hle⟩ := hr i g hi
    have hci : c i ≤ C := by
      have hsum := Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
      unfold C; linarith
    exact ⟨ζ, hζ, hgζ, fun y => (hle y).trans
      (div_le_div_of_nonneg_right hci (pow_nonneg ht.1.le _))⟩
  intro v B hb hu
  let f := value Ω v
  let μ (i : I) := volume.restrict (D i)
  let A := t ^ 2 * dirichlet v
  let L := B * ∫ x in Ω, |f x|
  have ha : 0 ≤ A := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hl : 0 ≤ L := mul_nonneg hb (integral_nonneg fun _ => abs_nonneg _)
  have hμ : volume.restrict Ω ≤ ∑ i, μ i := by
    rw [← Measure.sum_fintype]
    exact (Measure.restrict_mono_set _ hcov).trans Measure.restrict_iUnion_le
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (fun x => f x ^ 2) (μ i) :=
    ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).1 (Lp.memLp f)).mono_measure
      (Measure.restrict_mono_set _ inter_subset_left)
  calc
    _ = ∫ x in Ω, f x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [Real.inner_apply, sq, f]
    _ ≤ ∫ x, f x ^ 2 ∂(∑ i, μ i) := integral_mono_measure hμ (ae_of_all _ fun _ => sq_nonneg _)
      (integrable_finsetSum_measure.2 hi)
    _ = ∑ i, ∫ x, f x ^ 2 ∂μ i := integral_finsetSum_measure hi
    _ ≤ ∑ i, (c i + 2) * (A + L) := by
      refine Finset.sum_le_sum fun i _ =>
        (h i v B hb (fun g hg => hu g (mem_iUnion.2 ⟨i, hg⟩))).trans ?_
      rw [mul_assoc (c i), mul_assoc (2 : ℝ)]
      change c i * A + 2 * L ≤ _
      nlinarith only [ha, mul_nonneg (hc i).le hl]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) (add_nonneg ha hl)

/-- The squared `L²` norm on a bounded connected regular `C²` sublevel set is controlled
by a constant times `t²` times the squared gradient seminorm plus `t⁻³` times the
squared `L¹` norm, uniformly for `0 < t ≤ 1`. -/
theorem nash (hΩ : IsBoundedC2Domain Ω) : ∃ C > (0 : ℝ), ∀ t ∈ Ioc (0 : ℝ) 1, ∀ v : V Ω,
    ‖value Ω v‖ ^ 2 ≤ C * (t ^ 2 * dirichlet v + (∫ x in Ω, |value Ω v x|) ^ 2 / t ^ 3) := by
  obtain ⟨C, hc, h⟩ := sampling hΩ
  have : IsFiniteMeasure (volume.restrict Ω) := (domain hΩ).2.1
  refine ⟨C + C ^ 2, by positivity, fun t ht v => ?_⟩
  obtain ⟨S, -, he, hu⟩ := h t ht
  let f := value Ω v
  let L := ∫ x in Ω, |f x|
  have hl : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have ht' := ht.1
  have hi := ((Lp.memLp f).integrable (by norm_num)).abs
  have hb (g) (hg : g ∈ S) : |⟪f, g⟫| ≤ C / t ^ 3 * L := by
    obtain ⟨ζ, -, hζ, hle⟩ := he g hg
    rw [pairing (u := ⇑f) EventuallyEq.rfl hζ]
    refine abs_integral_le_integral_abs.trans ?_
    unfold L
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.const_mul _) ?_
    filter_upwards with x
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hle x) (abs_nonneg _)
  refine (hu v _ (by positivity) hb).trans ?_
  have hd : 0 ≤ dirichlet v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change C * (t ^ 2 * dirichlet v + C / t ^ 3 * L * L) ≤
    (C + C ^ 2) * (t ^ 2 * dirichlet v + L ^ 2 / t ^ 3)
  have h1 := mul_nonneg (sq_nonneg C) (mul_nonneg (sq_nonneg t) hd)
  have h2 : 0 ≤ C * (L ^ 2 / t ^ 3) := by positivity
  simp only [div_eq_mul_inv] at h2 ⊢
  linarith only [h1, h2]

end Domains.Biology.CancerGenomics.NutrientEnergyEvolution.Neumann
