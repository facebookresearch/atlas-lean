/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DrugWindowTumorControl
import MathlibExt.Analysis.FunctionalAnalysis.BanachSaks
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Physlib.Mathematics.Calculus.Gradient

/-!
# Existence of a minimizer for penalized drug-window control

The penalized problem replaces the two window constraints with a cost for violations.
The zero supply gives a competitor even if the window is empty. The proof below works directly
with the space–time formulation on the model's bounded open domain.

* Represent a state by the pair of its density and spatial gradient in the closure `X` of
  smooth test pairs. A terminal cutoff does not change this closure, since its norm contains
  no time derivatives. Multiplying both components by `exp (-a * t)` replaces the reaction
  term by a positive potential `a - d(s)` on the left of the equation.
* For existence, encode each test equation as a row `(r, l)` with `⟪z, r⟫ = l` for the unknown
  weighted state `z`. Add the rows enforcing `z ∈ X`. Integration in time bounds the initial
  trace by the row norm, so `(0, 1)` is outside the closed row space. Taking an orthogonal
  vector gives a solution (`solve`).
* To compare two solutions, test their difference against forward translates of smooth
  approximations. Translation towards the terminal time contracts the norm (`dissipative`).
  This bounds the density difference by the change of potential acting on the fixed limiting
  density (`stability`), without assuming time regularity of the approximating states.
* Extract a weakly convergent subsequence of supplies. Each concentration value is an inner
  product with a fixed kernel. Dominated convergence gives convergence of the penalties and,
  by the stability estimate, of the density cost. The supply cost is weakly lower semicontinuous.

## References

* [A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
  anti-tumor therapy model* (§2, pp. 2–3; §4, Theorem 2, p. 5)][kovtanyuk2024inversearxiv].
-/

open Real Set Filter Topology MeasureTheory Function
open scoped ContDiff RealInnerProductSpace
open Domains.Biology.CancerGenomics.DrugWindowConcentration
  Domains.Biology.CancerGenomics.DrugWindowTumorControl

noncomputable section

namespace Domains.Biology.CancerGenomics.DrugWindowPenalty

variable {n : ℕ} {P : Problem n}

/-! ### The energy space as a closed space of pairs -/

private abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Q (P : Problem n) := volume.restrict (cylinder P.Ω P.T)
private abbrev H (P : Problem n) := Lp ℝ 2 (Q P)
private abbrev G (P : Problem n) := Lp (V n) 2 (Q P)
private abbrev E (P : Problem n) := WithLp 2 (H P × G P)
private abbrev Z (P : Problem n) := Lp ℝ 2 (volume.restrict P.Ω)
private abbrev U (P : Problem n) := Lp ℝ 2 (volume.restrict (Ioo 0 P.T))
private abbrev Field (n : ℕ) := ℝ → V n → ℝ
private abbrev Test (P : Problem n) (φ : Field n) := IsTestFunction (Iio P.T ×ˢ P.Ω) φ
private abbrev Smooth (φ : Field n) := ContDiff ℝ ∞ (uncurry φ)
private def dx (φ : Field n) (p : ℝ × V n) := gradient (φ p.1) p.2
private def dt (φ : Field n) (p : ℝ × V n) := deriv (fun t => φ t p.2) p.1

section
variable {α F : Type} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private lemma norm2 (x : Lp F 2 μ) : ‖x‖ ^ 2 = ∫ p, ‖x p‖ ^ 2 ∂μ := by
  simp_rw [← real_inner_self_eq_norm_sq, L2.inner_def]

private lemma norm2_real {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ p, f p ^ 2 ∂μ := by
  rw [norm2]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with p hp using by simp [hp]

omit [InnerProductSpace ℝ F] in
private lemma tendsto_sq {x : ℕ → F} {y : F} :
    Tendsto x atTop (𝓝 y) ↔ Tendsto (fun i => ‖x i - y‖ ^ 2) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact ⟨fun h => by simpa using h.pow 2, fun h => by simpa using h.sqrt⟩

private def times {b : α → ℝ} (hb : MemLp b ⊤ μ) : Lp F 2 μ →L[ℝ] Lp F 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ⊤ 2 2 (hb.toLp b)

private lemma times_ae {b : α → ℝ} (hb : MemLp b ⊤ μ) (x : Lp F 2 μ) :
    times hb x =ᵐ[μ] fun p => b p • x p := by
  refine (ContinuousLinearMap.coeFn_holder (r := 2) (ContinuousLinearMap.lsmul ℝ ℝ)
    (hb.toLp b) x).trans ?_
  filter_upwards [hb.coeFn_toLp] with p hp using by rw [hp]; rfl

private lemma times_lower {b : α → ℝ} (hb : MemLp b ⊤ μ) {m : ℝ}
    (h : ∀ᵐ p ∂μ, m ≤ b p) (x : Lp F 2 μ) : m * ‖x‖ ^ 2 ≤ ⟪times hb x, x⟫ := by
  rw [norm2, ← integral_const_mul, L2.inner_def]
  apply integral_mono_ae (((memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable x)).mp (Lp.memLp x)).const_mul m) (L2.integrable_inner _ _)
  filter_upwards [times_ae hb x, h] with p hp hle
  simp only [hp, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

private lemma times_tendsto {b : ℕ → α → ℝ} {c : α → ℝ}
    (hb : ∀ i, MemLp (b i) ⊤ μ) (hc : MemLp c ⊤ μ) (x : Lp F 2 μ)
    {C : ℝ} (hC : ∀ i, ∀ᵐ p ∂μ, |b i p - c p| ≤ C)
    (hl : ∀ᵐ p ∂μ, Tendsto (fun i => b i p) atTop (𝓝 (c p))) :
    Tendsto (fun i => times (hb i) x) atTop (𝓝 (times hc x)) := by
  rw [tendsto_sq]
  let f := fun (i : ℕ) p => (b i p - c p) ^ 2 * ‖x p‖ ^ 2
  have he (i : ℕ) : ‖times (hb i) x - times hc x‖ ^ 2 = ∫ p, f i p ∂μ := by
    rw [norm2]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (times (hb i) x) (times hc x), times_ae (hb i) x,
      times_ae hc x] with p hp h1 h2
    rw [hp, Pi.sub_apply, h1, h2, ← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  have ht := tendsto_integral_of_dominated_convergence (μ := μ) (F := f) (f := fun _ => 0)
    (fun p => C ^ 2 * ‖x p‖ ^ 2)
    (fun i => (((hb i).aestronglyMeasurable.sub hc.aestronglyMeasurable).pow 2).mul
      ((Lp.aestronglyMeasurable x).norm.pow 2))
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable x)).mp
      (Lp.memLp x)).const_mul _) (by
        intro i
        filter_upwards [hC i] with p hp
        simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_norm]
        gcongr) (by
        filter_upwards [hl] with p hp
        simpa [f] using ((hp.sub_const (c p)).pow 2).mul_const (‖x p‖ ^ 2))
  simpa only [integral_zero] using ht

end

private lemma qBound (hP : P.Hypotheses) : Bornology.IsBounded (cylinder P.Ω P.T) :=
  (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self).prod hP.isBounded_Ω

private lemma qMeas (hP : P.Hypotheses) : MeasurableSet (cylinder P.Ω P.T) :=
  measurableSet_Ioo.prod hP.isOpen_Ω.measurableSet

private lemma onBounded {α F : Type} [MetricSpace α] [ProperSpace α] [MeasurableSpace α]
    [BorelSpace α] [NormedAddCommGroup F] [SecondCountableTopology F]
    {μ : Measure α} [IsFiniteMeasureOnCompacts μ] {s : Set α} (hs : Bornology.IsBounded s)
    {f : α → F} (hf : Continuous f) : MemLp f 2 (μ.restrict s) := by
  obtain ⟨C, hC⟩ := hs.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.mono_measure (Measure.restrict_mono subset_closure le_rfl) ?_
  have : IsFiniteMeasure (μ.restrict (closure s)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hs.isCompact_closure.measure_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_mem isClosed_closure.measurableSet).mono hC)

variable {φ ψ : Field n}

private lemma diffX (h : Smooth φ) (t : ℝ) : Differentiable ℝ (φ t) :=
  (h.differentiable (by simp)).comp (g := uncurry φ) (f := fun x => (t, x)) (by fun_prop)

private lemma diffT (h : Smooth φ) (x : V n) : Differentiable ℝ (fun t => φ t x) :=
  (h.differentiable (by simp)).comp (g := uncurry φ) (f := fun t => (t, x)) (by fun_prop)

private lemma contX (h : Smooth φ) : Continuous (dx φ) := by
  have h' : ContDiff ℝ ∞ (uncurry fun p : ℝ × V n => φ p.1) :=
    h.comp (f := fun p : (ℝ × V n) × V n => (p.1.1, p.2)) (by fun_prop)
  exact (InnerProductSpace.toDual ℝ (V n)).symm.continuous.comp
    (Continuous.fderiv h' continuous_snd (by simp))

private lemma contT (h : Smooth φ) : Continuous (dt φ) := by
  have h' : ContDiff ℝ ∞ (uncurry fun (p : ℝ × V n) (t : ℝ) => φ t p.2) :=
    h.comp (f := fun p : (ℝ × V n) × ℝ => (p.2, p.1.2)) (by fun_prop)
  exact (Continuous.fderiv h' continuous_fst (by simp)).clm_apply continuous_const

-- A test contributes three pieces of data: the density-gradient pair in `E`,
-- its time derivative in `H` (density only), and its initial trace in `Z`.
private def jet (hP : P.Hypotheses) (h : Smooth φ) : E P :=
  WithLp.toLp 2 ((onBounded (qBound hP) h.continuous).toLp _,
    (onBounded (qBound hP) (contX h)).toLp _)

private def vel (hP : P.Hypotheses) (h : Smooth φ) : H P :=
  (onBounded (qBound hP) (contT h)).toLp _

private def tr (hP : P.Hypotheses) (h : Smooth φ) : Z P :=
  (onBounded hP.isBounded_Ω (diffX h 0).continuous).toLp _

private lemma jet_fst (hP : P.Hypotheses) (h : Smooth φ) :
    (jet hP h).fst =ᵐ[Q P] uncurry φ := (onBounded (qBound hP) h.continuous).coeFn_toLp

private lemma jet_snd (hP : P.Hypotheses) (h : Smooth φ) :
    (jet hP h).snd =ᵐ[Q P] dx φ := (onBounded (qBound hP) (contX h)).coeFn_toLp

private lemma vel_ae (hP : P.Hypotheses) (h : Smooth φ) :
    vel hP h =ᵐ[Q P] dt φ := MemLp.coeFn_toLp _

private lemma tr_ae (hP : P.Hypotheses) (h : Smooth φ) :
    tr hP h =ᵐ[volume.restrict P.Ω] φ 0 := MemLp.coeFn_toLp _

private lemma test_add {φ ψ : Field n} (h : Test P φ) (k : Test P ψ) : Test P (φ + ψ) :=
  ⟨h.1.add k.1, h.2.1.add k.2.1, (tsupport_add (uncurry φ) (uncurry ψ)).trans
    (union_subset h.2.2 k.2.2)⟩

private lemma test_mul {φ : Field n} (h : Test P φ) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    Test P (fun t x => b t * φ t x) :=
  ⟨(hb.comp contDiff_fst).mul h.1, h.2.1.mul_left (f := b ∘ Prod.fst),
    tsupport_mul_subset_right.trans h.2.2⟩

private lemma test_zero (P : Problem n) : Test P 0 := by
  refine ⟨contDiff_const, HasCompactSupport.zero, ?_⟩
  change tsupport (0 : ℝ × V n → ℝ) ⊆ _
  simp

private lemma pair_eq {x y : E P} (h : x.fst = y.fst) (k : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h k)

private lemma jet_add {φ ψ : Field n} (hP : P.Hypotheses) (h : Test P φ) (k : Test P ψ) :
    jet hP (test_add h k).1 = jet hP h.1 + jet hP k.1 ∧
    vel hP (test_add h k).1 = vel hP h.1 + vel hP k.1 ∧
    tr hP (test_add h k).1 = tr hP h.1 + tr hP k.1 := by
  refine ⟨pair_eq ?_ ?_, ?_, ?_⟩
  · exact MemLp.toLp_add (onBounded (qBound hP) h.1.continuous)
      (onBounded (qBound hP) k.1.continuous)
  · apply Lp.ext
    refine (jet_snd hP (test_add h k).1).trans (EventuallyEq.trans ?_
      (Lp.coeFn_add (jet hP h.1).snd (jet hP k.1).snd).symm)
    filter_upwards [jet_snd hP h.1, jet_snd hP k.1] with p hp hq
    rw [Pi.add_apply, hp, hq]
    exact gradient_add (diffX h.1 p.1 p.2) (diffX k.1 p.1 p.2)
  · apply Lp.ext
    refine (vel_ae hP (test_add h k).1).trans (EventuallyEq.trans ?_
      (Lp.coeFn_add (vel hP h.1) (vel hP k.1)).symm)
    filter_upwards [vel_ae hP h.1, vel_ae hP k.1] with p hp hq
    rw [Pi.add_apply, hp, hq]
    exact deriv_add (diffT h.1 _ _) (diffT k.1 _ _)
  · exact MemLp.toLp_add (onBounded hP.isBounded_Ω (diffX h.1 0).continuous)
      (onBounded hP.isBounded_Ω (diffX k.1 0).continuous)

private lemma dx_mul {φ : Field n} (h : Smooth φ) (b : ℝ → ℝ) (p : ℝ × V n) :
    dx (fun t x => b t * φ t x) p = b p.1 • dx φ p :=
  gradient_const_mul (b p.1) (diffX h p.1 p.2)

private lemma jet_smul {φ : Field n} (hP : P.Hypotheses) (h : Test P φ) (a : ℝ) :
    let k : Test P (a • φ) := test_mul h (b := fun _ => a) contDiff_const
    jet hP k.1 = a • jet hP h.1 ∧ vel hP k.1 = a • vel hP h.1 ∧ tr hP k.1 = a • tr hP h.1 := by
  intro k
  refine ⟨pair_eq ?_ ?_, ?_, ?_⟩
  · exact MemLp.toLp_const_smul a (onBounded (qBound hP) h.1.continuous)
  · apply Lp.ext
    refine (jet_snd hP k.1).trans (EventuallyEq.trans ?_
      (Lp.coeFn_smul a (jet hP h.1).snd).symm)
    filter_upwards [jet_snd hP h.1] with p hp
    rw [Pi.smul_apply, hp]
    exact dx_mul h.1 (fun _ => a) p
  · apply Lp.ext
    refine (vel_ae hP k.1).trans (EventuallyEq.trans ?_
      (Lp.coeFn_smul a (vel hP h.1)).symm)
    filter_upwards [vel_ae hP h.1] with p hp
    rw [Pi.smul_apply, hp]
    exact deriv_const_mul a (diffT h.1 _ _)
  · exact MemLp.toLp_const_smul a (onBounded hP.isBounded_Ω (diffX h.1 0).continuous)

private lemma jet_zero (hP : P.Hypotheses) :
    jet hP (test_zero P).1 = 0 ∧ vel hP (test_zero P).1 = 0 ∧ tr hP (test_zero P).1 = 0 := by
  simpa only [zero_smul] using jet_smul hP (test_zero P) 0

private def tests (hP : P.Hypotheses) : Submodule ℝ (E P) where
  carrier := {z | ∃ φ, ∃ h : Test P φ, jet hP h.1 = z}
  zero_mem' := ⟨_, test_zero P, (jet_zero hP).1⟩
  add_mem' := by
    rintro _ _ ⟨φ, h, rfl⟩ ⟨ψ, k, rfl⟩
    exact ⟨_, test_add h k, (jet_add hP h k).1⟩
  smul_mem' := by
    rintro a _ ⟨φ, h, rfl⟩
    exact ⟨_, test_mul h (b := fun _ => a) contDiff_const, (jet_smul hP h a).1⟩

private abbrev X (hP : P.Hypotheses) := (tests hP).topologicalClosure

private lemma approx (hP : P.Hypotheses) {z : E P} (hz : z ∈ X hP) :
    ∃ φ : ℕ → Field n, ∃ h : ∀ i, Test P (φ i),
      Tendsto (fun i => jet hP (h i).1) atTop (𝓝 z) := by
  obtain ⟨v, hv, hvz⟩ := mem_closure_iff_seq_limit.mp
    (show z ∈ closure (tests hP : Set (E P)) from hz)
  change ∀ i, ∃ φ, ∃ h : Test P φ, jet hP h.1 = v i at hv
  choose φ h he using hv
  exact ⟨φ, h, by simp_rw [he]; exact hvz⟩

private lemma liftBound (hP : P.Hypotheses) {b : ℝ → ℝ} (hb : ContinuousOn b (Icc 0 P.T)) :
    MemLp (fun p : ℝ × V n => b p.1) ⊤ (Q P) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  have hm : MapsTo Prod.fst (cylinder P.Ω P.T) (Icc 0 P.T) :=
    fun _ hp => Ioo_subset_Icc_self hp.1
  refine memLp_top_of_bound ((hb.comp continuous_fst.continuousOn hm).aestronglyMeasurable
    (qMeas hP)) C ?_
  filter_upwards [ae_restrict_mem (qMeas hP)] with p hp using hC _ (Ioo_subset_Icc_self hp.1)

private def scale {b : ℝ → ℝ} (hb : MemLp (fun p : ℝ × V n => b p.1) ⊤ (Q P))
    (z : E P) : E P := WithLp.toLp 2 (times hb z.fst, times hb z.snd)

private lemma scale_jet {b : ℝ → ℝ} (hP : P.Hypotheses) (hb : ContDiff ℝ ∞ b)
    {φ : Field n} (h : Smooth φ) :
    scale (P := P) (b := b) (liftBound hP hb.continuous.continuousOn) (jet hP h) =
      jet hP (φ := fun t x => b t * φ t x) ((hb.comp contDiff_fst).mul h) := by
  let k : Smooth (fun t x => b t * φ t x) := (hb.comp contDiff_fst).mul h
  let m := liftBound hP hb.continuous.continuousOn
  apply pair_eq
  · apply Lp.ext
    refine (times_ae m (jet hP h).fst).trans (EventuallyEq.trans ?_ (jet_fst hP k).symm)
    filter_upwards [jet_fst hP h] with p hp using by rw [hp]; rfl
  · apply Lp.ext
    refine (times_ae m (jet hP h).snd).trans (EventuallyEq.trans ?_ (jet_snd hP k).symm)
    filter_upwards [jet_snd hP h] with p hp using by rw [hp, dx_mul h]

private lemma scale_mem {b : ℝ → ℝ} (hP : P.Hypotheses) (hb : ContDiff ℝ ∞ b)
    {z : E P} (hz : z ∈ X hP) :
    scale (P := P) (b := b) (liftBound hP hb.continuous.continuousOn) z ∈ X hP := by
  obtain ⟨φ, h, ht⟩ := approx hP hz
  let m := liftBound hP hb.continuous.continuousOn
  have hc : Continuous (scale (P := P) (b := b) m) :=
    (WithLp.prod_continuous_toLp ..).comp
      (((times m).continuous.comp (WithLp.continuous_fst ..)).prodMk
        ((times m).continuous.comp (WithLp.continuous_snd ..)))
  apply (tests hP).isClosed_topologicalClosure.mem_of_tendsto ((hc.tendsto _).comp ht)
  exact Eventually.of_forall fun i => (tests hP).le_topologicalClosure
    ⟨_, test_mul (h i) hb, (scale_jet hP hb (h i).1).symm⟩

-- Cutting off near the terminal time costs nothing in the spatial energy norm.
private lemma jet_mem (hP : P.Hypotheses) {φ : Field n}
    (h : IsTestFunction (univ ×ˢ P.Ω) φ) : jet hP h.1 ∈ X hP := by
  let b (i : ℕ) (t : ℝ) := smoothTransition ((i : ℝ) * (P.T - t) - 1)
  have hb (i : ℕ) : ContDiff ℝ ∞ (b i) :=
    smoothTransition.contDiff.comp (f := fun t => (i : ℝ) * (P.T - t) - 1) (by fun_prop)
  have ht (i : ℕ) : Test P (fun t x => b i t * φ t x) := by
    refine ⟨((hb i).comp contDiff_fst).mul h.1, h.2.1.mul_left (f := b i ∘ Prod.fst), ?_⟩
    intro p hp
    refine ⟨?_, (h.2.2 (tsupport_mul_subset_right (f := b i ∘ Prod.fst) hp)).2⟩
    have hk : tsupport (b i ∘ (Prod.fst : ℝ × V n → ℝ)) ⊆
        {q | 1 ≤ (i : ℝ) * (P.T - q.1)} := by
      apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
      intro q hq
      change 1 ≤ (i : ℝ) * (P.T - q.1)
      exact le_of_not_gt fun hq' => hq (smoothTransition.zero_of_nonpos (sub_nonpos.mpr hq'.le))
    have he : 1 ≤ (i : ℝ) * (P.T - p.1) := hk (tsupport_mul_subset_left hp)
    change p.1 < P.T
    exact lt_of_not_ge fun hl => (not_lt_of_ge he)
      ((mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg i) (sub_nonpos.mpr hl)).trans_lt
        zero_lt_one)
  let m := fun i => liftBound hP (hb i).continuous.continuousOn
  have htend {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : Lp F 2 (Q P)) :
      Tendsto (fun i => times (m i) x) atTop (𝓝 x) := by
    have hc : MemLp (fun _ => (1 : ℝ)) ⊤ (Q P) := memLp_top_const _
    have he : times hc x = x := by
      apply Lp.ext
      simpa only [one_smul] using times_ae hc x
    conv_rhs => rw [← he]
    apply times_tendsto (C := 1)
    · exact fun i => Eventually.of_forall fun p => abs_le.mpr
        ⟨by dsimp [b]; linarith [smoothTransition.nonneg ((i : ℝ) * (P.T - p.1) - 1)],
          by dsimp [b]; linarith [smoothTransition.le_one ((i : ℝ) * (P.T - p.1) - 1)]⟩
    · filter_upwards [ae_restrict_mem (qMeas hP)] with p hp
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const
        (sub_pos.mpr hp.1.2)).eventually (eventually_ge_atTop 2)] with i hi
      exact (smoothTransition.one_of_one_le (by linarith : 1 ≤ (i : ℝ) * (P.T - p.1) - 1)).symm
  have hl := ((WithLp.prod_continuous_toLp 2 (H P) (G P)).tendsto _).comp
    ((htend (jet hP h.1).fst).prodMk_nhds (htend (jet hP h.1).snd))
  apply (tests hP).isClosed_topologicalClosure.mem_of_tendsto hl
  exact Eventually.of_forall fun i => (tests hP).le_topologicalClosure
    ⟨_, ht i, (scale_jet hP (hb i) h.1).symm⟩

private lemma jet_dist (hP : P.Hypotheses) {φ : Field n} (h : Smooth φ) {z : E P}
    {y : Field n} {g : ℝ → V n → V n}
    (hy : z.fst =ᵐ[Q P] uncurry y) (hg : z.snd =ᵐ[Q P] uncurry g) :
    ‖jet hP h - z‖ ^ 2 = ∫ p in cylinder P.Ω P.T,
      ((φ p.1 p.2 - y p.1 p.2) ^ 2 + ‖gradient (φ p.1) p.2 - g p.1 p.2‖ ^ 2) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, norm2, norm2, ← integral_add]
  · apply integral_congr_ae
    filter_upwards [jet_fst hP h, jet_snd hP h, hy, hg,
      Lp.coeFn_sub (jet hP h).fst z.fst, Lp.coeFn_sub (jet hP h).snd z.snd] with p h1 h2 h3 h4 h5 h6
    change ‖((jet hP h).fst - z.fst) p‖ ^ 2 + ‖((jet hP h).snd - z.snd) p‖ ^ 2 = _
    rw [h5, h6, Pi.sub_apply, Pi.sub_apply, h1, h2, h3, h4, Real.norm_eq_abs, sq_abs]
    rfl
  all_goals exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)

private lemma energy_iff (hP : P.Hypotheses) {z : E P} {y : Field n} {g : ℝ → V n → V n}
    (hy : z.fst =ᵐ[Q P] uncurry y) (hg : z.snd =ᵐ[Q P] uncurry g) :
    IsDirichletEnergy P.Ω P.T y g ↔ z ∈ X hP := by
  constructor
  · rintro ⟨_, _, φ, h, ht⟩
    have hh : Tendsto (fun i => jet hP (h i).1) atTop (𝓝 z) := by
      rw [tendsto_sq]
      simp_rw [fun i => jet_dist hP (h i).1 hy hg]
      exact ht
    exact (tests hP).isClosed_topologicalClosure.mem_of_tendsto hh
      (.of_forall fun i => jet_mem hP (h i))
  · intro hz
    obtain ⟨φ, h, ht⟩ := approx hP hz
    refine ⟨(Lp.memLp _).ae_eq hy, (Lp.memLp _).ae_eq hg, φ,
      fun i => ⟨(h i).1, (h i).2.1, fun p hp => ⟨mem_univ _, ((h i).2.2 hp).2⟩⟩, ?_⟩
    rw [tendsto_sq] at ht
    simp_rw [fun i => jet_dist hP (h i).1 hy hg] at ht
    exact ht

/-! ### Existence by separation of the test equations -/

private lemma integrate_time {f : ℝ × V n → ℝ} (hP : P.Hypotheses)
    (hf : Integrable f (Q P)) :
    (∫ p, f p ∂Q P) = ∫ x in P.Ω, ∫ t in (0)..P.T, f (t, x) := by
  have hq : Q P = (volume.restrict (Ioo 0 P.T)).prod (volume.restrict P.Ω) :=
    (Measure.prod_restrict _ _).symm
  rw [hq] at hf ⊢
  rw [integral_prod_symm _ hf]
  simp_rw [intervalIntegral.integral_of_le hP.T_pos.le, restrict_Ioo_eq_restrict_Ioc]

private lemma trace_eq (hP : P.Hypotheses) {φ : Field n} (h : Test P φ) :
    ⟪(jet hP h.1).fst, vel hP h.1⟫ = -(‖tr hP h.1‖ ^ 2) / 2 := by
  let f := fun p => uncurry φ p * dt φ p
  have he : ⟪(jet hP h.1).fst, vel hP h.1⟫ = ∫ p, f p ∂Q P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [jet_fst hP h.1, vel_ae hP h.1] with p hp hv
    rw [Real.inner_apply, hp, hv]
  have hf := (onBounded (μ := volume) (qBound hP) h.1.continuous).integrable_mul
    (onBounded (qBound hP) (contT h.1))
  rw [he, integrate_time hP (show Integrable f (Q P) from hf), tr, norm2_real,
    ← integral_neg, ← integral_div]
  apply setIntegral_congr_fun hP.isOpen_Ω.measurableSet
  intro x _
  have hder (t : ℝ) : HasDerivAt (fun s => φ s x ^ 2 / 2) (f (t, x)) t := by
    convert (((diffT h.1 x t).hasDerivAt.pow 2).div_const (2 : ℝ)) using 1
    simp only [f, uncurry_apply_pair, dt]
    ring
  have he0 : φ P.T x = 0 := by
    by_contra hn
    exact lt_irrefl P.T (h.2.2 (subset_closure
      (show (P.T, x) ∈ support (uncurry φ) from hn))).1
  have hc : Continuous f := h.1.continuous.mul (contT h.1)
  change (∫ t in (0)..P.T, f (t, x)) = -(φ 0 x ^ 2) / 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := P.T) (fun t _ => hder t)
    ((hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _), he0]
  ring

private abbrev Rows (P : Problem n) := WithLp 2 (E P × ℝ)

-- The first two entries of a row are `A* φ - ∂ₜφ` and `B* ∇φ`. Here `A` and `B` act
-- on the density and the gradient respectively. Keeping these operators separate lets us
-- compare solutions when the potential `A` varies but the diffusivity `B` stays fixed.
private def row (hP : P.Hypotheses) (A : H P →L[ℝ] H P) (B : G P →L[ℝ] G P)
    {φ : Field n} (h : Smooth φ) : E P :=
  WithLp.toLp 2 (A.adjoint (jet hP h).fst - vel hP h, B.adjoint (jet hP h).snd)

private lemma row_apply (hP : P.Hypotheses) (A : H P →L[ℝ] H P) (B : G P →L[ℝ] G P)
    {φ : Field n} (h : Smooth φ) (z : E P) :
    ⟪z, row hP A B h⟫ = ⟪A z.fst, (jet hP h).fst⟫ - ⟪z.fst, vel hP h⟫ +
      ⟪B z.snd, (jet hP h).snd⟫ := by
  rw [WithLp.prod_inner_apply]
  simp only [row, WithLp.ofLp_toLp, inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

private def equations (hP : P.Hypotheses) (A : H P →L[ℝ] H P) (B : G P →L[ℝ] G P)
    (u : Z P) : Submodule ℝ (Rows P) where
  carrier := {w | ∃ φ, ∃ h : Test P φ, ∃ v ∈ (tests hP)ᗮ,
    row hP A B h.1 + v = w.fst ∧ ⟪u, tr hP h.1⟫ = w.snd}
  zero_mem' := by
    obtain ⟨hx, hv, ht⟩ := jet_zero hP
    refine ⟨_, test_zero P, 0, Submodule.zero_mem _, ?_, ?_⟩
    · simp [row, hx, hv]
    · rw [ht, inner_zero_right]; rfl
  add_mem' := by
    rintro w w' ⟨φ, h, v, hv, he, hu⟩ ⟨ψ, k, v', hv', he', hu'⟩
    obtain ⟨hx, hd, ht⟩ := jet_add hP h k
    refine ⟨_, test_add h k, v + v', Submodule.add_mem _ hv hv', ?_, ?_⟩
    · change _ = w.fst + w'.fst
      rw [← he, ← he', add_add_add_comm, row, hx, hd]
      congr 1
      apply pair_eq
      · change A.adjoint ((jet hP h.1).fst + (jet hP k.1).fst) - _ =
          (A.adjoint (jet hP h.1).fst - _) + (A.adjoint (jet hP k.1).fst - _)
        rw [map_add, add_sub_add_comm]
      · exact map_add B.adjoint _ _
    · change _ = w.snd + w'.snd
      rw [ht, inner_add_right, hu, hu']
  smul_mem' := by
    rintro a w ⟨φ, h, v, hv, he, hu⟩
    obtain ⟨hx, hd, ht⟩ := jet_smul hP h a
    have k : Test P (a • φ) := test_mul h (b := fun _ => a) contDiff_const
    refine ⟨_, k, a • v, Submodule.smul_mem _ a hv, ?_, ?_⟩
    · change _ = a • w.fst
      rw [← he, smul_add, row, hx, hd]
      congr 1
      apply pair_eq
      · change A.adjoint (a • (jet hP h.1).fst) - _ = a • (A.adjoint (jet hP h.1).fst - _)
        rw [map_smul, smul_sub]
      · exact map_smul B.adjoint _ _
    · change _ = a * w.snd
      rw [ht, real_inner_smul_right, hu]

private def Solves (hP : P.Hypotheses) (A : H P →L[ℝ] H P) (B : G P →L[ℝ] G P)
    (z : E P) : Prop :=
  z ∈ X hP ∧ ∀ φ, ∀ h : Test P φ,
    ⟪A z.fst, (jet hP h.1).fst⟫ - ⟪z.fst, vel hP h.1⟫ + ⟪B z.snd, (jet hP h.1).snd⟫ =
      ⟪hP.memLp_y₀.toLp P.y₀, tr hP h.1⟫

private lemma row_bound (hP : P.Hypotheses) {A : H P →L[ℝ] H P} {B : G P →L[ℝ] G P}
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ y, δ * ‖y‖ ^ 2 ≤ ⟪A y, y⟫)
    (hb : ∀ g, δ * ‖g‖ ^ 2 ≤ ⟪B g, g⟫) (u : Z P) (w : Rows P)
    (hw : w ∈ equations hP A B u) : δ * w.snd ^ 2 ≤ ‖u‖ ^ 2 * ‖w.fst‖ ^ 2 := by
  obtain ⟨φ, h, v, hv, he, ht⟩ := hw
  let x := jet hP h.1
  let z := tr hP h.1
  have h1 : δ * ‖x‖ ^ 2 + ‖z‖ ^ 2 / 2 ≤ ‖x‖ * ‖w.fst‖ := by
    apply le_trans _ (real_inner_le_norm x w.fst)
    rw [← he, inner_add_right, hv x ⟨_, h, rfl⟩, row_apply, WithLp.prod_norm_sq_eq_of_L2]
    change _ ≤ ⟪A x.fst, x.fst⟫ - ⟪x.fst, vel hP h.1⟫ + ⟪B x.snd, x.snd⟫ + 0
    have htr : ⟪x.fst, vel hP h.1⟫ = -(‖z‖ ^ 2) / 2 := trace_eq hP h
    linarith [ha x.fst, hb x.snd]
  have h2 : δ * ‖z‖ ^ 2 ≤ ‖w.fst‖ ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ.le, sq_nonneg (δ * ‖x‖ - ‖w.fst‖)]
  rw [← ht, ← sq_abs]
  calc
    _ ≤ δ * (‖u‖ * ‖z‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm u z
    _ = ‖u‖ ^ 2 * (δ * ‖z‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

-- The vertical unit vector is outside the closed space of rows, so some orthogonal
-- vector has a nonzero last coordinate. Normalize that coordinate to -1.
private lemma solve (hP : P.Hypotheses) {A : H P →L[ℝ] H P} {B : G P →L[ℝ] G P}
    {δ : ℝ} (hδ : 0 < δ) (ha : ∀ y, δ * ‖y‖ ^ 2 ≤ ⟪A y, y⟫)
    (hb : ∀ g, δ * ‖g‖ ^ 2 ≤ ⟪B g, g⟫) : ∃ z, Solves hP A B z := by
  let u := hP.memLp_y₀.toLp P.y₀
  let L := equations hP A B u
  let e : Rows P := WithLp.toLp 2 (0, 1)
  have hn : e ∉ Lᗮᗮ := by
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    have hclosed : IsClosed {w : Rows P | δ * w.snd ^ 2 ≤ ‖u‖ ^ 2 * ‖w.fst‖ ^ 2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    intro h
    have hx := closure_minimal (s := (L : Set (Rows P)))
      (fun w hw => row_bound hP hδ ha hb u w hw) hclosed h
    change δ * (1 : ℝ) ^ 2 ≤ ‖u‖ ^ 2 * ‖(0 : E P)‖ ^ 2 at hx
    simp [hδ.not_ge] at hx
  rw [Submodule.mem_orthogonal] at hn
  push Not at hn
  obtain ⟨w, hw, hn⟩ := hn
  have hn' : w.snd ≠ 0 := by
    rw [WithLp.prod_inner_apply] at hn
    change ⟪w.fst, (0 : E P)⟫ + ⟪w.snd, (1 : ℝ)⟫ ≠ 0 at hn
    simpa [Real.inner_apply] using hn
  have hw' (r : E P) (l : ℝ) (hr : WithLp.toLp 2 (r, l) ∈ L) :
      ⟪w.fst, r⟫ + l * w.snd = 0 := by
    have he := hw _ hr
    rw [WithLp.prod_inner_apply, Real.inner_apply] at he
    rw [real_inner_comm r]
    exact he
  have hx : w.fst ∈ X hP := by
    rw [X, ← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal']
    intro v hv
    have hz := jet_zero hP
    have he := hw' v 0 ⟨_, test_zero P, v, hv, by simp [row, hz.1, hz.2.1],
      by rw [hz.2.2, inner_zero_right]; rfl⟩
    simpa using he
  refine ⟨(-w.snd⁻¹) • w.fst, (X hP).smul_mem _ hx, ?_⟩
  intro φ h
  rw [← row_apply, real_inner_smul_left]
  have he := hw' (row hP A B h.1) ⟪u, tr hP h.1⟫
    ⟨_, h, 0, Submodule.zero_mem _, add_zero _, rfl⟩
  rw [eq_neg_of_add_eq_zero_left he]
  change _ = ⟪u, tr hP h.1⟫
  field_simp

/-! ### Dissipation for a difference with zero initial data -/

private def shift (φ : Field n) (s : ℝ) : Field n := fun t x => φ (t + s) x

private lemma shift_smooth {φ : Field n} (h : Smooth φ) (s : ℝ) : Smooth (shift φ s) :=
  h.comp (f := fun p : ℝ × V n => (p.1 + s, p.2)) (by fun_prop)

private lemma shift_test {φ : Field n} (h : Test P φ) {s : ℝ} (hs : 0 ≤ s) :
    Test P (shift φ s) := by
  let e := (Homeomorph.addRight s).prodCongr (Homeomorph.refl (V n))
  refine ⟨shift_smooth h.1 s, h.2.1.comp_homeomorph e, ?_⟩
  change tsupport (uncurry φ ∘ e) ⊆ _
  rw [tsupport_comp_eq_preimage]
  intro p hp
  have he := h.2.2 hp
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right hs) he.1, he.2⟩

private lemma past_end {φ : Field n} (h : Test P φ) {t : ℝ} (ht : P.T ≤ t) (x : V n) :
    φ t x = 0 ∧ dx φ (t, x) = 0 := by
  have he (u : V n) : φ t u = 0 := by
    by_contra hn
    exact ht.not_gt (h.2.2 (subset_closure
      (show (t, u) ∈ support (uncurry φ) from hn))).1
  refine ⟨he x, ?_⟩
  change gradient (φ t) x = 0
  rw [funext he]
  exact gradient_const x 0

private lemma later_le (hP : P.Hypotheses) {s : ℝ} (hs : 0 ≤ s) {f : ℝ × V n → ℝ}
    (hc : Continuous f) (hn : ∀ p, 0 ≤ f p) (hz : ∀ t, P.T ≤ t → ∀ x, f (t, x) = 0) :
    (∫ p, f (p.1 + s, p.2) ∂Q P) ≤ ∫ p, f p ∂Q P := by
  have : IsFiniteMeasure (Q P) :=
    ⟨by rw [Q, Measure.restrict_apply_univ]; exact (qBound hP).measure_lt_top⟩
  have hi {g : ℝ × V n → ℝ} (hg : Continuous g) : Integrable g (Q P) :=
    (onBounded (qBound hP) hg).integrable (by norm_num)
  have hc' : Continuous (fun p : ℝ × V n => f (p.1 + s, p.2)) := by fun_prop
  have hq : Q P = (volume.restrict (Ioo 0 P.T)).prod (volume.restrict P.Ω) :=
    (Measure.prod_restrict _ _).symm
  have hi' := hi hc'
  have hi0 := hi hc
  rw [hq] at hi' hi0 ⊢
  rw [integral_prod_symm _ hi', integral_prod_symm _ hi0]
  apply integral_mono hi'.integral_prod_right hi0.integral_prod_right
  intro x
  let g := fun t => f (t, x)
  have hg : Continuous g := hc.comp (continuous_id.prodMk continuous_const)
  change (∫ t in Ioo 0 P.T, g (t + s)) ≤ ∫ t in Ioo 0 P.T, g t
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hP.T_pos.le,
    ← intervalIntegral.integral_of_le hP.T_pos.le, intervalIntegral.integral_comp_add_right,
    zero_add]
  have he : (∫ t in P.T..P.T + s, g t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (by
      rw [uIcc_of_le (le_add_of_nonneg_right hs)]
      exact fun t ht => hz t ht.1 x)]
    simp
  calc
    _ ≤ ∫ t in (0)..P.T + s, g t := intervalIntegral.integral_mono_interval hs
      (le_add_of_nonneg_left hP.T_pos.le) le_rfl (.of_forall fun t => hn (t, x))
      (hg.intervalIntegrable _ _)
    _ = _ := by rw [← intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable 0 P.T) (hg.intervalIntegrable P.T _), he, add_zero]

private lemma shift_norm (hP : P.Hypotheses) {φ : Field n} (h : Test P φ)
    {s : ℝ} (hs : 0 ≤ s) : ‖(jet hP (shift_smooth h.1 s)).fst‖ ≤ ‖(jet hP h.1).fst‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖(onBounded (μ := volume) (qBound hP) (shift_smooth h.1 s).continuous).toLp _‖ ^ 2 ≤
    ‖(onBounded (μ := volume) (qBound hP) h.1.continuous).toLp _‖ ^ 2
  rw [norm2_real, norm2_real]
  exact later_le hP hs (f := fun p => uncurry φ p ^ 2) (h.1.continuous.pow 2)
    (fun _ => sq_nonneg _) (fun t ht x => by simp [(past_end h ht x).1])

private lemma shift_dist (hP : P.Hypotheses) {φ ψ : Field n} (h : Test P φ) (k : Test P ψ)
    {s : ℝ} (hs : 0 ≤ s) :
    dist (jet hP (shift_smooth h.1 s)) (jet hP (shift_smooth k.1 s)) ≤
    dist (jet hP h.1) (jet hP k.1) := by
  rw [dist_eq_norm, dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have hd {θ : Field n} (ht : Smooth θ) :
      (jet hP ht).snd =ᵐ[Q P] uncurry (fun t => gradient (θ t)) := jet_snd hP ht
  rw [jet_dist hP _ (jet_fst hP _) (hd _), jet_dist hP _ (jet_fst hP _) (hd _)]
  apply later_le hP hs (f := fun p => (uncurry φ p - uncurry ψ p) ^ 2 +
    ‖dx φ p - dx ψ p‖ ^ 2)
  · exact ((h.1.continuous.sub k.1.continuous).pow 2).add
      (((contX h.1).sub (contX k.1)).norm.pow 2)
  · intro p; positivity
  · intro t ht x
    simp [(past_end h ht x).1, (past_end k ht x).1, (past_end h ht x).2, (past_end k ht x).2]

private lemma shift_cont (hP : P.Hypotheses) {φ : Field n} (h : Test P φ)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun i => jet hP (shift_smooth h.1 (s i))) atTop (𝓝 (jet hP h.1)) := by
  let f (a : ℝ) (p : ℝ × V n) := (φ (p.1 + a) p.2 - φ p.1 p.2) ^ 2 +
    ‖dx φ (p.1 + a, p.2) - dx φ p‖ ^ 2
  have hc : Continuous (uncurry f) := by
    have h1 : Continuous (uncurry φ) := h.1.continuous
    have h2 := contX h.1
    change Continuous (fun p : ℝ × ℝ × V n =>
      (uncurry φ (p.2.1 + p.1, p.2.2) - uncurry φ p.2) ^ 2 +
        ‖dx φ (p.2.1 + p.1, p.2.2) - dx φ p.2‖ ^ 2)
    fun_prop
  have hI := continuous_parametric_integral_of_continuous (μ := Q P) hc
    (qBound hP).isCompact_closure
  have he : (Q P).restrict (closure (cylinder P.Ω P.T)) = Q P := by
    rw [Q, Measure.restrict_restrict isClosed_closure.measurableSet,
      inter_eq_self_of_subset_right subset_closure]
  simp_rw [he] at hI
  have hz : (∫ p, f 0 p ∂Q P) = 0 := by simp [f]
  rw [tendsto_sq, ← hz]
  have hd : (jet hP h.1).snd =ᵐ[Q P] uncurry (fun t => gradient (φ t)) := jet_snd hP h.1
  simp_rw [fun i => jet_dist hP (shift_smooth h.1 (s i)) (jet_fst hP h.1) hd]
  exact (hI.tendsto _).comp hs

private lemma shift_deriv (hP : P.Hypotheses) {φ : Field n} (h : Smooth φ) (y : H P) (s : ℝ) :
    HasDerivAt (fun a => ⟪y, (jet hP (shift_smooth h a)).fst⟫)
      ⟪y, vel hP (shift_smooth h s)⟫ s := by
  let f (a : ℝ) (p : ℝ × V n) := y p * φ (p.1 + a) p.2
  let g (a : ℝ) (p : ℝ × V n) := y p * dt φ (p.1 + a, p.2)
  have e (a : ℝ) : ⟪y, (jet hP (shift_smooth h a)).fst⟫ = ∫ p, f a p ∂Q P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [jet_fst hP (shift_smooth h a)] with p hp
    rw [Real.inner_apply, hp]
    rfl
  have d (x : V n) (t a : ℝ) : HasDerivAt (fun b => φ (t + b) x) (dt φ (t + a, x)) a := by
    simpa [dt, Function.comp_def] using! (diffT h x (t + a)).hasDerivAt.comp a
      ((hasDerivAt_id' a).const_add t)
  have e' : ⟪y, vel hP (shift_smooth h s)⟫ = ∫ p, g s p ∂Q P := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [vel_ae hP (shift_smooth h s)] with p hp
    rw [Real.inner_apply, hp]
    have hd : HasDerivAt (fun t => φ (t + s) p.2) (dt φ (p.1 + s, p.2)) p.1 := by
      simpa [dt, Function.comp_def] using! (diffT h p.2 (p.1 + s)).hasDerivAt.comp p.1
        ((hasDerivAt_id' p.1).add_const s)
    exact congrArg (y p * ·) hd.deriv
  have hf (a : ℝ) : Integrable (f a) (Q P) := (Lp.memLp y).integrable_mul
    (onBounded (qBound hP) (shift_smooth h a).continuous)
  have hc : Continuous (fun q : ℝ × ℝ × V n => dt φ (q.2.1 + q.1, q.2.2)) :=
    (contT h).comp (f := fun q : ℝ × ℝ × V n => (q.2.1 + q.1, q.2.2)) (by fun_prop)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod
    (qBound hP).isCompact_closure).exists_bound_of_continuousOn hc.continuousOn
  have : IsFiniteMeasure (Q P) :=
    ⟨by rw [Q, Measure.restrict_apply_univ]; exact (qBound hP).measure_lt_top⟩
  have hg : Continuous (fun p : ℝ × V n => dt φ (p.1 + s, p.2)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  simp_rw [e, e']
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := f) (F' := g)
    (bound := fun p => ‖y p‖ * C) (Icc_mem_nhds (by linarith : s - 1 < s)
      (by linarith : s < s + 1)) (.of_forall fun a => (hf a).aestronglyMeasurable)
    (hf s) ((Lp.aestronglyMeasurable y).mul hg.aestronglyMeasurable) ?_
    (((Lp.memLp y).integrable (by norm_num)).norm.mul_const C) ?_).2
  · filter_upwards [ae_restrict_mem (qMeas hP)] with p hp a ha
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hC (a, p) ⟨ha, subset_closure hp⟩) (norm_nonneg _))
  · exact .of_forall fun p a _ => (d p.2 p.1 a).const_mul _

private lemma shift_limit (hP : P.Hypotheses) {φ : ℕ → Field n} (h : ∀ i, Test P (φ i))
    {z : E P} (ht : Tendsto (fun i => jet hP (h i).1) atTop (𝓝 z)) {s : ℕ → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hl : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun i => jet hP (shift_smooth (h i).1 (s i))) atTop (𝓝 z) := by
  rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε
  obtain ⟨j, hj⟩ := (ht (ε / 4) (by positivity)).exists
  filter_upwards [ht (ε / 4) (by positivity),
    Metric.tendsto_nhds.mp (shift_cont hP (h j) hl) (ε / 4) (by positivity)] with i hi hsi
  let x := fun i => jet hP (h i).1
  let w := fun j => jet hP (shift_smooth (h j).1 (s i))
  have hh : dist (w i) (w j) ≤ dist (x i) (x j) := shift_dist hP (h i) (h j) (hs i)
  change dist (w i) z < ε
  change dist (x i) z < _ at hi
  change dist (x j) z < _ at hj
  change dist (w j) (x j) < _ at hsi
  linarith [dist_triangle (w i) (w j) z, dist_triangle (w j) (x j) z,
    dist_triangle_right (x i) (x j) z]

-- A translated test moves towards the terminal time, where it vanishes. Its norm
-- cannot increase. Apply the mean value theorem before passing to the energy limit.
private lemma dissipative (hP : P.Hypotheses) {z : E P} (hz : z ∈ X hP)
    (w : E P) (hw : ∀ φ, ∀ h : Test P φ, ⟪z.fst, vel hP h.1⟫ = ⟪w, jet hP h.1⟫) :
    ⟪w, z⟫ ≤ 0 := by
  let r := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hr (i) : 0 < r i := by unfold r; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (i : ℕ) : ∃ φ, ∃ h : Test P φ, dist (jet hP h.1) z < r i := by
    obtain ⟨_, ⟨φ, h, rfl⟩, he⟩ := Metric.mem_closure_iff.mp
      (show z ∈ closure (tests hP : Set (E P)) from hz) _ (hr i)
    exact ⟨φ, h, by rwa [dist_comm]⟩
  choose φ h hd using hex
  have hlim : Tendsto (fun i => jet hP (h i).1) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun i => (hd i).le) hr0
  have hm (i : ℕ) : ∃ s ∈ Ioo 0 (r i),
      ⟪w, jet hP (shift_smooth (h i).1 s)⟫ ≤ r i := by
    let a := fun s => jet hP (shift_smooth (h i).1 s)
    let f := fun s => ⟪z.fst, (a s).fst⟫
    let g := fun s => ⟪z.fst, vel hP (shift_smooth (h i).1 s)⟫
    have hder (s) : HasDerivAt f (g s) s := shift_deriv hP (h i).1 z.fst s
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f g (hr i)
      (fun x _ => (hder x).continuousAt.continuousWithinAt) (fun x _ => hder x)
    refine ⟨s, hs, ?_⟩
    rw [← hw _ (shift_test (h i) hs.1.le)]
    change g s ≤ _
    rw [he, sub_zero, div_le_iff₀ (hr i)]
    have he0 : a 0 = jet hP (h i).1 := by
      have hz' : shift (φ i) 0 = φ i := by ext; simp [shift]
      simp only [a, hz']
    have hdist := (WithLp.dist_fst_le (jet hP (h i).1) z).trans (hd i).le
    have hnorm := shift_norm hP (h i) (hr i).le
    have hnf : ‖(a (r i)).fst‖ ≤ ‖(a 0).fst‖ := by rwa [he0]
    have hd' : ‖z.fst - (a 0).fst‖ ≤ r i := by
      rw [he0, ← dist_eq_norm, dist_comm]
      exact hdist
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hd' 2
    rw [norm_sub_sq_real] at hsq
    unfold f
    nlinarith [real_inner_le_norm z.fst (a (r i)).fst,
      mul_le_mul_of_nonneg_left hnf (norm_nonneg z.fst),
      sq_nonneg (‖z.fst‖ - ‖(a 0).fst‖)]
  choose s hs he using hm
  have hs0 := squeeze_zero (fun i => (hs i).1.le) (fun i => (hs i).2.le) hr0
  exact le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner
    (shift_limit hP h hlim (fun i => (hs i).1.le) hs0)) hr0 he

private lemma stability (hP : P.Hypotheses) {A A' : H P →L[ℝ] H P} {B : G P →L[ℝ] G P}
    {z z' : E P} (h : Solves hP A B z) (h' : Solves hP A' B z')
    (ha : ∀ y, ‖y‖ ^ 2 ≤ ⟪A y, y⟫) (hb : ∀ g, 0 ≤ ⟪B g, g⟫) :
    ‖z.fst - z'.fst‖ ≤ ‖A z'.fst - A' z'.fst‖ := by
  let w : E P := WithLp.toLp 2 (A z.fst - A' z'.fst, B z.snd - B z'.snd)
  have hd : ⟪w, z - z'⟫ ≤ 0 := by
    apply dissipative hP ((X hP).sub_mem h.1 h'.1)
    intro φ k
    rw [WithLp.prod_inner_apply]
    change ⟪z.fst - z'.fst, _⟫ = ⟪A z.fst - A' z'.fst, (jet hP k.1).fst⟫ +
      ⟪B z.snd - B z'.snd, (jet hP k.1).snd⟫
    simp only [inner_sub_left]
    linarith [h.2 φ k, h'.2 φ k]
  rw [WithLp.prod_inner_apply] at hd
  change ⟪A z.fst - A' z'.fst, z.fst - z'.fst⟫ +
    ⟪B z.snd - B z'.snd, z.snd - z'.snd⟫ ≤ 0 at hd
  have hy := ha (z.fst - z'.fst)
  have hg := hb (z.snd - z'.snd)
  have hi := abs_le.mp (abs_real_inner_le_norm (A z'.fst - A' z'.fst) (z.fst - z'.fst))
  simp only [map_sub, inner_sub_left] at hd hy hg hi
  by_contra! hn
  nlinarith [mul_pos (sub_pos.mpr hn) ((norm_nonneg _).trans_lt hn)]

/-! ### Removing the exponential weight -/

private lemma kBound (hP : P.Hypotheses) : MemLp (fun p : ℝ × V n => P.k p.2) ⊤ (Q P) := by
  obtain ⟨_, b, ha, hab⟩ := hP.k_bounds
  refine memLp_top_of_bound (hP.measurable_k.comp measurable_snd).aestronglyMeasurable b ?_
  filter_upwards [ae_restrict_mem (qMeas hP)] with p hp
  obtain ⟨hl, hu⟩ := hab p.2 hp.2
  rwa [Real.norm_eq_abs, abs_of_pos (ha.trans_le hl)]

private def diffusion (hP : P.Hypotheses) : G P →L[ℝ] G P := times (kBound hP)

private lemma diffusion_lower (hP : P.Hypotheses) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ g, δ * ‖g‖ ^ 2 ≤ ⟪diffusion hP g, g⟫ := by
  obtain ⟨a, _, ha, hab⟩ := hP.k_bounds
  refine ⟨min a 1, lt_min ha zero_lt_one, min_le_right _ _, fun g => times_lower _ ?_ g⟩
  filter_upwards [ae_restrict_mem (qMeas hP)] with p hp
  exact (min_le_left _ _).trans (hab _ hp.2).1

private def potential (hP : P.Hypotheses) (a : ℝ) {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 P.T)) : H P →L[ℝ] H P :=
  times (liftBound hP (continuousOn_const.sub hc : ContinuousOn (fun t => a - c t) _))

private lemma potential_lower (hP : P.Hypotheses) {a : ℝ} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 P.T)) (ha : ∀ t ∈ Icc 0 P.T, c t ≤ a - 1) (y : H P) :
    ‖y‖ ^ 2 ≤ ⟪potential hP a hc y, y⟫ := by
  rw [← one_mul (‖y‖ ^ 2)]
  apply times_lower
  filter_upwards [ae_restrict_mem (qMeas hP)] with p hp
  change 1 ≤ a - c p.1
  linarith [ha _ (Ioo_subset_Icc_self hp.1)]

private def wt (a t : ℝ) := exp (a * t)

private lemma wt_smooth (a : ℝ) : ContDiff ℝ ∞ (wt a) := by unfold wt; fun_prop

private lemma wt_cancel (a t : ℝ) : wt a t * wt (-a) t = 1 := by
  rw [wt, wt, ← exp_add, neg_mul, add_neg_cancel, exp_zero]

private def weighted (hP : P.Hypotheses) (a : ℝ) (z : E P) : E P :=
  scale (b := wt a) (liftBound hP (wt_smooth a).continuous.continuousOn) z

private lemma wt_fst (hP : P.Hypotheses) (a : ℝ) (z : E P) :
    (weighted hP a z).fst =ᵐ[Q P] fun p => wt a p.1 * z.fst p := times_ae _ _

private lemma wt_snd (hP : P.Hypotheses) (a : ℝ) (z : E P) :
    (weighted hP a z).snd =ᵐ[Q P] fun p => wt a p.1 • z.snd p := times_ae _ _

private lemma weighted_cancel (hP : P.Hypotheses) (a : ℝ) (z : E P) :
    weighted hP a (weighted hP (-a) z) = z := by
  apply pair_eq
  · apply Lp.ext
    filter_upwards [wt_fst hP a (weighted hP (-a) z), wt_fst hP (-a) z] with p h k
    rw [h, k, ← mul_assoc, wt_cancel, one_mul]
  · apply Lp.ext
    filter_upwards [wt_snd hP a (weighted hP (-a) z), wt_snd hP (-a) z] with p h k
    rw [h, k, smul_smul, wt_cancel, one_smul]

private lemma weighted_mem (hP : P.Hypotheses) (a : ℝ) (z : E P) :
    weighted hP a z ∈ X hP ↔ z ∈ X hP := by
  refine ⟨fun h => ?_, scale_mem hP (wt_smooth a)⟩
  have he : weighted hP (-a) (weighted hP a z) ∈ X hP := scale_mem hP (wt_smooth (-a)) h
  rwa [show weighted hP (-a) (weighted hP a z) = z by
    simpa only [neg_neg] using weighted_cancel hP (-a) z] at he

private lemma wt_deriv {φ : Field n} (h : Smooth φ) (a : ℝ) (p : ℝ × V n) :
    dt (fun t x => wt a t * φ t x) p = wt a p.1 * (a * φ p.1 p.2 + dt φ p) := by
  have e := (((hasDerivAt_id' p.1).const_mul a).exp).mul (diffT h p.2 p.1).hasDerivAt
  unfold dt wt
  exact e.deriv.trans (by ring)

private lemma combine (f x u v : H P) (g w : G P) :
    ⟪f, x⟫ - ⟪u, v⟫ + ⟪g, w⟫ =
      ∫ p, (f p * x p - u p * v p + ⟪g p, w p⟫) ∂Q P := by
  have h₁ := L2.integrable_inner (𝕜 := ℝ) f x
  have h₂ := L2.integrable_inner (𝕜 := ℝ) u v
  have h₃ := L2.integrable_inner (𝕜 := ℝ) g w
  rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_sub h₁ h₂,
    ← integral_add (h₁.sub' h₂) h₃]
  simp only [Real.inner_apply]

-- Test the weighted equation with `exp (a * t) φ`. Its extra time derivative cancels
-- the shift by `a`, and the multiplier at the initial trace is one.
private lemma weight_identity (hP : P.Hypotheses) {a : ℝ} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 P.T)) {z : E P} {y : Field n} {g : ℝ → V n → V n}
    (hy : (weighted hP a z).fst =ᵐ[Q P] uncurry y)
    (hg : (weighted hP a z).snd =ᵐ[Q P] uncurry g) {φ : Field n} (h : Test P φ) :
    let k := test_mul h (wt_smooth a)
    (⟪potential hP a hc z.fst, (jet hP k.1).fst⟫ - ⟪z.fst, vel hP k.1⟫ +
      ⟪diffusion hP z.snd, (jet hP k.1).snd⟫ = ⟪hP.memLp_y₀.toLp P.y₀, tr hP k.1⟫) ↔
    (∫ p in cylinder P.Ω P.T, (-(y p.1 p.2 * dt φ p) + P.k p.2 * ⟪g p.1 p.2, dx φ p⟫ -
      c p.1 * y p.1 p.2 * φ p.1 p.2)) = ∫ x in P.Ω, P.y₀ x * φ 0 x := by
  intro k
  have hv : potential hP a hc z.fst =ᵐ[Q P] fun p => (a - c p.1) * z.fst p := times_ae _ _
  have hd : diffusion hP z.snd =ᵐ[Q P] fun p => P.k p.2 • z.snd p := times_ae _ _
  apply iff_of_eq
  congr 1
  · rw [combine (P := P)]
    apply integral_congr_ae
    filter_upwards [hv, hd, jet_fst hP k.1, jet_snd hP k.1, vel_ae hP k.1,
      hy.symm.trans (wt_fst hP a z), hg.symm.trans (wt_snd hP a z)]
      with p h1 h2 h3 h4 h5 h6 h7
    change y p.1 p.2 = _ at h6
    change g p.1 p.2 = _ at h7
    rw [h1, h2, h3, h4, h5, h6, h7, dx_mul h.1,
      wt_deriv h.1, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left]
    simp only [Function.uncurry]
    ring
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP.memLp_y₀.coeFn_toLp, tr_ae hP k.1] with x hx ht
    rw [Real.inner_apply, hx, ht]
    simp [wt]

private lemma state_iff (hP : P.Hypotheses) {a : ℝ} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 P.T)) {z : E P} {y : Field n} {g : ℝ → V n → V n}
    (hy : (weighted hP a z).fst =ᵐ[Q P] uncurry y)
    (hg : (weighted hP a z).snd =ᵐ[Q P] uncurry g) :
    IsWeakSolution P.Ω P.k c P.y₀ P.T y g ↔ Solves hP (potential hP a hc) (diffusion hP) z := by
  rw [IsWeakSolution, energy_iff hP hy hg, weighted_mem, Solves]
  refine and_congr_right fun _ => ⟨fun H φ h => ?_, fun H φ h => ?_⟩
  · let ψ := fun t x => wt (-a) t * φ t x
    have he : (fun t x => wt a t * ψ t x) = φ := by
      ext t x
      simp [ψ, ← mul_assoc, wt_cancel]
    have hp : Test P ψ := test_mul h (wt_smooth (-a))
    have hh := H ψ hp
    have hr := (weight_identity hP (a := a) (z := z) (y := y) (g := g) hc hy hg hp).mpr hh
    simpa only [he] using hr
  · exact (weight_identity hP (a := a) (z := z) (y := y) (g := g) hc hy hg h).mp
      (H _ (test_mul h (wt_smooth a)))

private lemma solve_for (hP : P.Hypotheses) {a : ℝ} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 P.T)) (ha : ∀ t ∈ Icc 0 P.T, c t ≤ a - 1) :
    ∃ z, Solves hP (potential hP a hc) (diffusion hP) z := by
  obtain ⟨δ, hδ, hδ', hd⟩ := diffusion_lower hP
  exact solve hP hδ (fun y => (mul_le_of_le_one_left (sq_nonneg _) hδ').trans
    (potential_lower hP hc ha y)) hd

private lemma unweight (hP : P.Hypotheses) {a : ℝ} {c : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 P.T)) {z : E P}
    (hz : Solves hP (potential hP a hc) (diffusion hP) z) :
    IsWeakSolution P.Ω P.k c P.y₀ P.T (curry (weighted hP a z).fst)
      (curry (weighted hP a z).snd) :=
  (state_iff hP (a := a) (z := z) hc (y := curry (weighted hP a z).fst)
    (g := curry (weighted hP a z).snd) EventuallyEq.rfl EventuallyEq.rfl).mpr hz

-- Only the supplies require subsequence extraction. Choose one weight for the entire
-- sequence and its limit, then apply dominated convergence to the potential times the
-- fixed limit state, not to the sequence of states.
private lemma state_limit (hP : P.Hypotheses) {c : ℕ → ℝ → ℝ} {d : ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (c i) (Icc 0 P.T)) (hd : ContinuousOn d (Icc 0 P.T))
    {C : ℝ} (hb : ∀ i, ∀ t ∈ Icc 0 P.T, |c i t| ≤ C)
    (hl : ∀ t ∈ Icc 0 P.T, Tendsto (fun i => c i t) atTop (𝓝 (d t)))
    {y : ℕ → Field n} {g : ℕ → ℝ → V n → V n}
    (h : ∀ i, IsWeakSolution P.Ω P.k (c i) P.y₀ P.T (y i) (g i)) :
    ∃ Y G, IsWeakSolution P.Ω P.k d P.y₀ P.T Y G ∧
      Tendsto (fun i => ∫ p in cylinder P.Ω P.T, y i p.1 p.2 ^ 2) atTop
        (𝓝 (∫ p in cylinder P.Ω P.T, Y p.1 p.2 ^ 2)) := by
  let a := C + 1
  have hd' (t) (ht : t ∈ Icc 0 P.T) : |d t| ≤ C :=
    le_of_tendsto' (hl t ht).abs (fun i => hb i t ht)
  obtain ⟨z, hz⟩ := solve_for hP (a := a) hd (fun t ht => by
    simpa [a] using (abs_le.mp (hd' t ht)).2)
  let x (i : ℕ) : E P := WithLp.toLp 2 (((h i).1.1).toLp _, ((h i).1.2.1).toLp _)
  let v (i : ℕ) := weighted hP (-a) (x i)
  have hv (i) : Solves hP (potential hP a (hc i)) (diffusion hP) (v i) := by
    apply (state_iff hP (a := a) (z := v i) (y := y i) (g := g i) (hc i) ?_ ?_).mp (h i)
    · unfold v
      rw [weighted_cancel]
      exact (h i).1.1.coeFn_toLp
    · unfold v
      rw [weighted_cancel]
      exact (h i).1.2.1.coeFn_toLp
  have hA : Tendsto (fun i => potential hP a (hc i) z.fst) atTop
      (𝓝 (potential hP a hd z.fst)) := by
    apply times_tendsto (C := C + C)
    · intro i
      filter_upwards [ae_restrict_mem (qMeas hP)] with p hp
      have ht := Ioo_subset_Icc_self hp.1
      change |a - c i p.1 - (a - d p.1)| ≤ C + C
      rw [show a - c i p.1 - (a - d p.1) = d p.1 - c i p.1 by ring]
      exact (abs_sub _ _).trans (add_le_add (hd' p.1 ht) (hb i p.1 ht))
    · filter_upwards [ae_restrict_mem (qMeas hP)] with p hp
      exact tendsto_const_nhds.sub (hl p.1 (Ioo_subset_Icc_self hp.1))
  obtain ⟨δ, hδ, _, hk⟩ := diffusion_lower hP
  have hy : Tendsto (fun i => (v i).fst) atTop (𝓝 z.fst) := by
    rw [tendsto_iff_norm_sub_tendsto_zero] at hA ⊢
    apply squeeze_zero (fun _ => norm_nonneg _) _ hA
    intro i
    exact stability hP (hv i) hz (potential_lower hP (hc i) fun t ht => by
      simpa [a] using (abs_le.mp (hb i t ht)).2)
      (fun w => (mul_nonneg hδ.le (sq_nonneg _)).trans (hk w))
  have ht : Tendsto (fun i => (weighted hP a (v i)).fst) atTop (𝓝 (weighted hP a z).fst) :=
    ((times (F := ℝ) (liftBound hP (wt_smooth a).continuous.continuousOn)).continuous.tendsto
      z.fst).comp hy
  simp only [v, weighted_cancel] at ht
  refine ⟨_, _, unweight hP hd hz, ?_⟩
  have he (i) : ‖(x i).fst‖ ^ 2 = ∫ p in cylinder P.Ω P.T, y i p.1 p.2 ^ 2 :=
    norm2_real (h i).1.1
  simp_rw [← he]
  have he' : ‖(weighted hP a z).fst‖ ^ 2 =
      ∫ p in cylinder P.Ω P.T, (weighted hP a z).fst p ^ 2 := by
    simp only [norm2, Real.norm_eq_abs, sq_abs]
  have ht' := ht.norm.pow 2
  rw [he'] at ht'
  exact ht'

/-! ### Weak convergence of supplies and pointwise convergence of concentrations -/

private abbrev Supply (P : Problem n) (u : ℝ → ℝ) := MemLp u 2 (volume.restrict (Ioo 0 P.T))
private abbrev conc (P : Problem n) (u : ℝ → ℝ) := drugConcentration P.M₀ u

private lemma cont_conc (hP : P.Hypotheses) {u : ℝ → ℝ} (hu : Supply P u) :
    ContinuousOn (conc P u) (Icc 0 P.T) := by
  apply continuousOn_drugConcentration hP.T_pos.le
  rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Icc]
  exact hu.integrable (by norm_num)

private lemma cont_growth (hP : P.Hypotheses) : Continuous P.d := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨L, hL⟩ := hP.lipschitzOnWith_d (|x| + 1)
  exact hL.continuousOn.continuousAt (Icc_mem_nhds
    (by linarith [neg_abs_le x]) (by linarith [le_abs_self x]))

private lemma first_state (hP : P.Hypotheses) : ∃ y g, P.IsState (fun _ => 0) y g := by
  have hc := (cont_growth hP).comp_continuousOn
    (cont_conc hP (u := fun _ => 0) MemLp.zero)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨z, hz⟩ := solve_for hP (a := C + 1) hc fun t ht => by
    rw [add_sub_cancel_right]
    exact (le_abs_self _).trans (hC t ht)
  exact ⟨_, _, unweight hP hc hz⟩

private lemma observation (hP : P.Hypotheses) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    ∃ k : U P, ‖k‖ ≤ ‖(memLp_const (μ := volume.restrict (Ioo 0 P.T))
        (p := 2) (1 : ℝ)).toLp _‖ ∧
      ∀ u, ∀ hu : Supply P u, ⟪k, hu.toLp u⟫ = conc P u t := by
  let f := fun τ => exp (-P.M₀ * (t - τ))
  have hf : Supply P f := onBounded (isCompact_Icc.isBounded.subset Ioo_subset_Icc_self)
    (by unfold f; fun_prop)
  have hk := hf.indicator (measurableSet_Ioo (a := 0) (b := t)).nullMeasurableSet
  refine ⟨hk.toLp _, Lp.norm_le_norm_of_ae_le ?_, ?_⟩
  · filter_upwards [hk.coeFn_toLp, (memLp_const (μ := volume.restrict (Ioo 0 P.T))
      (p := 2) (1 : ℝ)).coeFn_toLp] with τ h1 h2
    rw [h1, h2, norm_one]
    by_cases hτ : τ ∈ Ioo 0 t
    · rw [indicator_of_mem hτ, Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hP.M₀_pos.le) (sub_nonneg.mpr hτ.2.le)
    · simp [indicator_of_notMem hτ]
  · intro u hu
    have hs : Ioo 0 t ⊆ Ioo 0 P.T := Ioo_subset_Ioo_right ht.2
    rw [L2.inner_def, conc, drugConcentration_eq_integral, intervalIntegral.integral_of_le ht.1,
      ← restrict_Ioo_eq_restrict_Ioc, ← Measure.restrict_restrict_of_subset hs,
      ← integral_indicator (μ := volume.restrict (Ioo 0 P.T)) measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp, hu.coeFn_toLp] with τ h1 h2
    rw [Real.inner_apply, h1, h2]
    by_cases hτ : τ ∈ Ioo 0 t <;> simp [hτ, f]

private lemma penalty_limit {T R b : ℝ} (hb : 0 ≤ b) {s : ℕ → ℝ → ℝ} {r : ℝ → ℝ}
    (hc : ∀ i, ContinuousOn (s i) (Icc 0 T))
    (hR : ∀ i, ∀ t ∈ Icc 0 T, |s i t| ≤ R)
    (hl : ∀ t ∈ Icc 0 T, Tendsto (fun i => s i t) atTop (𝓝 (r t)))
    {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun i => ∫ t in Ioo b T, f (s i t)) atTop (𝓝 (∫ t in Ioo b T, f (r t))) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  have hs : Ioo b T ⊆ Icc 0 T := fun _ ht => ⟨hb.trans ht.1.le, ht.2.le⟩
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun i => ((hf.comp_continuousOn (hc i)).mono hs).aestronglyMeasurable measurableSet_Ioo)
    (integrable_const _) ?_ ?_
  · intro i
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hC _ (abs_le.mp (hR i t (hs ht)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (hf.tendsto _).comp (hl t (hs ht))

-- The affine lower bound for the control cost is exact at the weak limit.
private lemma least_cost (hP : P.Hypotheses) {ε j : ℝ}
    {y : ℕ → Field n} {u : ℕ → ℝ → ℝ} (hu : ∀ i, Supply P (u i)) {v : U P}
    (hv : ∀ w : U P, Tendsto (fun i => ⟪w, (hu i).toLp (u i)⟫) atTop (𝓝 ⟪w, v⟫))
    (hj : Tendsto (fun i => P.penalizedCost ε (y i) (u i)) atTop (𝓝 j))
    {Y : Field n} (hy : Tendsto (fun i => ∫ p in cylinder P.Ω P.T, y i p.1 p.2 ^ 2) atTop
      (𝓝 (∫ p in cylinder P.Ω P.T, Y p.1 p.2 ^ 2)))
    (hw : Tendsto (fun i => windowPenalty P.sPlus P.sMinus P.t₀ P.T (conc P (u i))) atTop
      (𝓝 (windowPenalty P.sPlus P.sMinus P.t₀ P.T (conc P v)))) :
    P.penalizedCost ε Y v ≤ j := by
  have hl := ((hv v).const_mul 2).sub_const (‖v‖ ^ 2)
  rw [real_inner_self_eq_norm_sq, show 2 * ‖v‖ ^ 2 - ‖v‖ ^ 2 = ‖v‖ ^ 2 by ring] at hl
  have he : (∫ t in Ioo 0 P.T, v t ^ 2) = ‖v‖ ^ 2 := by
    simp only [norm2, Real.norm_eq_abs, sq_abs]
  rw [Problem.penalizedCost, Problem.cost, he]
  refine le_of_tendsto_of_tendsto' (((hy.const_mul (1 / 2)).add
    (hl.const_mul (P.controlCost / 2))).add (hw.const_mul ε⁻¹)) hj ?_
  intro i
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  apply mul_le_mul_of_nonneg_left _ (half_pos hP.controlCost_pos).le
  rw [← norm2_real (hu i)]
  have hn := sq_nonneg ‖v - (hu i).toLp (u i)‖
  rw [norm_sub_sq_real] at hn
  linarith

private lemma limit_triple (hP : P.Hypotheses) {ε j L : ℝ}
    {y : ℕ → Field n} {g : ℕ → ℝ → V n → V n} {u : ℕ → ℝ → ℝ}
    (hu : ∀ i, Supply P (u i)) (hs : ∀ i, P.IsState (u i) (y i) (g i))
    (hb : ∀ i, ‖(hu i).toLp (u i)‖ ≤ L) {v : U P}
    (hv : ∀ w : U P, Tendsto (fun i => ⟪w, (hu i).toLp (u i)⟫) atTop (𝓝 ⟪w, v⟫))
    (hj : Tendsto (fun i => P.penalizedCost ε (y i) (u i)) atTop (𝓝 j)) :
    ∃ Y G, P.IsState v Y G ∧ P.penalizedCost ε Y v ≤ j := by
  let R := ‖(memLp_const (μ := volume.restrict (Ioo 0 P.T)) (p := 2) (1 : ℝ)).toLp _‖ * L
  have hR (i) (t) (ht : t ∈ Icc 0 P.T) : |conc P (u i) t| ≤ R := by
    obtain ⟨k, hk, he⟩ := observation hP ht
    rw [← he _ (hu i)]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hk (hb i) (norm_nonneg _) (norm_nonneg _))
  have hl (t) (ht : t ∈ Icc 0 P.T) :
      Tendsto (fun i => conc P (u i) t) atTop (𝓝 (conc P v t)) := by
    obtain ⟨k, _, he⟩ := observation hP ht
    have hx := he _ (Lp.memLp v)
    rw [Lp.toLp_coeFn] at hx
    simpa only [he _ (hu _), hx] using hv k
  have hc := fun i => cont_conc hP (hu i)
  have hd := cont_growth hP
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hd.continuousOn
  obtain ⟨Y, G, hs', hy⟩ := state_limit hP (C := C)
    (fun i => hd.comp_continuousOn (hc i)) (hd.comp_continuousOn (cont_conc hP (Lp.memLp v)))
    (fun i t ht => hC _ (abs_le.mp (hR i t ht))) (fun t ht => (hd.tendsto _).comp (hl t ht)) hs
  refine ⟨Y, G, hs', least_cost hP hu hv hj hy ?_⟩
  exact (penalty_limit le_rfl hc hR hl (continuous_ceilingPenalty P.sPlus)).add
    (penalty_limit hP.t₀_pos.le hc hR hl (continuous_floorPenalty P.sMinus))

private lemma supply_bound (hP : P.Hypotheses) {ε C : ℝ} (hε : 0 < ε)
    {u : ℝ → ℝ} (hu : Supply P u) {y : Field n} (hc : P.penalizedCost ε y u ≤ C) :
    ‖hu.toLp u‖ ≤ √(C / (P.controlCost / 2)) := by
  apply Real.le_sqrt_of_sq_le
  rw [norm2_real, le_div_iff₀ (half_pos hP.controlCost_pos), mul_comm]
  refine le_trans ?_ ((P.cost_le_penalizedCost hε y u).trans hc)
  unfold Problem.cost
  exact le_add_of_nonneg_left (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))

end Domains.Biology.CancerGenomics.DrugWindowPenalty

open Domains.Biology.CancerGenomics.DrugWindowPenalty
open MathlibExt.Analysis.FunctionalAnalysis.BanachSaksWanted

namespace WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted

/-- **Existence of a penalized optimal control.** Let the problem `P` satisfy (i)–(ii) with
`λ > 0`, `s₋ > 0` and `t₀ > 0` (`Problem.Hypotheses`). Then for every `ε > 0` the penalized
Problem (P_ε) has a solution: a supply `u ∈ L²(0, T)` with state `(y, g)` minimizing
`J_ε(y, u) = J(y, u) + ε⁻¹ (∫_{(0, T)} (s - s₊)₊² + ∫_{(t₀, T)} (s₋ - s)₊²)` among all supplies in
`L²(0, T)` with a state (`Problem.IsPenaltyOptimal`).

Source: A. Kovtanyuk, C. Kuttler, K. Koshel and A. Chebotarev, *Inverse extremal problem for an
anti-tumor therapy model*, arXiv:2407.08345 (2024), Theorem 2,
https://doi.org/10.48550/arXiv.2407.08345. -/
public theorem exists_isPenaltyOptimal {n : ℕ} (P : Problem n) (hP : P.Hypotheses)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y g u, P.IsPenaltyOptimal ε y g u := by
  let S := {r : ℝ | ∃ y g u, Supply P u ∧ P.IsState u y g ∧ P.penalizedCost ε y u = r}
  have hS : S.Nonempty := by
    obtain ⟨y, g, h⟩ := first_state hP
    exact ⟨_, y, g, _, MemLp.zero, h, rfl⟩
  have hB : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, g, u, _, _, rfl⟩
    exact (P.cost_nonneg hP.controlCost_pos.le y u).trans (P.cost_le_penalizedCost hε y u)
  obtain ⟨r, hr, ht, hm⟩ := exists_seq_tendsto_sInf hS hB
  change ∀ i, ∃ y g u, Supply P u ∧ P.IsState u y g ∧ P.penalizedCost ε y u = r i at hm
  choose y g u hu hs he using hm
  have hb (i : ℕ) : ‖(hu i).toLp (u i)‖ ≤ √(r 0 / (P.controlCost / 2)) :=
    supply_bound hP hε (hu i) ((he i).le.trans (hr (Nat.zero_le i)))
  obtain ⟨σ, hσ, v, hv⟩ := exists_subseq_tendsto_real_dual_of_norm_le
    (x := fun i => (hu i).toLp (u i)) hb
  have hl : Tendsto (fun i => P.penalizedCost ε (y (σ i)) (u (σ i))) atTop (𝓝 (sInf S)) := by
    simp_rw [he]
    exact ht.comp hσ.tendsto_atTop
  obtain ⟨Y, G, hY, hmin⟩ := limit_triple hP (v := v) (y := y ∘ σ) (g := g ∘ σ) (u := u ∘ σ)
    (fun i => hu (σ i)) (fun i => hs (σ i)) (fun i => hb (σ i)) (fun w => hv (innerSL ℝ w)) hl
  exact ⟨Y, G, v, ⟨Lp.memLp v, hY⟩, fun y' g' u' hu' hs' =>
    hmin.trans (csInf_le hB ⟨y', g', u', hu', hs', rfl⟩)⟩

end WantedExt.Biology.CancerGenomics.DrugWindowTumorControlWanted
