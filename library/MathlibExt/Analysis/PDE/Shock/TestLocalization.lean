/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Localization of distributions on compact scalar tests
-/

@[expose] public section

namespace MathlibExt.Analysis.PDE.Shock

open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

/-!
## Compact scalar tests and local integration by parts

The coefficient needs one derivative only in an open neighborhood of the
support. No extension of its derivative to the boundary is required.
-/

section Test

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D V : Set E} {f g : E → ℝ} {x : E}

/-- Derivative of a scalar function in a fixed direction. -/
def dir (v : E) (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x v

/-- A smooth scalar test with compact support contained in the given set. -/
structure Test (D : Set E) (f : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  inside : tsupport f ⊆ D

lemma Test.mono (hf : Test D f) (h : D ⊆ V) : Test V f :=
  ⟨hf.smooth, hf.compact, hf.inside.trans h⟩

lemma Test.zero (D : Set E) : Test D 0 := by
  exact ⟨contDiff_const, HasCompactSupport.zero, by simp⟩

lemma Test.add (hf : Test D f) (hg : Test D g) : Test D (f + g) :=
  ⟨hf.smooth.add hg.smooth, hf.compact.add hg.compact,
    (tsupport_add f g).trans (union_subset hf.inside hg.inside)⟩

lemma Test.sub (hf : Test D f) (hg : Test D g) : Test D (f - g) :=
  ⟨hf.smooth.sub hg.smooth, hf.compact.sub hg.compact,
    (tsupport_sub f g).trans (union_subset hf.inside hg.inside)⟩

lemma Test.mul (hf : Test D f) (hg : ContDiff ℝ ∞ g) : Test D (f * g) :=
  ⟨hf.smooth.mul hg, hf.compact.mul_right,
    (tsupport_mul_subset_left (g := g)).trans hf.inside⟩

lemma Test.mul_on (hf : Test D f) (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) :
    Test D (f * g) := by
  refine ⟨?_, hf.compact.mul_right, (tsupport_mul_subset_left (g := g)).trans hf.inside⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact hf.smooth.contDiffAt.mul (hg.contDiffAt (hD.mem_nhds (hf.inside hx)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]

lemma Test.diff (hf : Test D f) : Differentiable ℝ f :=
  hf.smooth.differentiable (by simp)

lemma Test.dir (hf : Test D f) (v : E) : Test D (Shock.dir v f) :=
  ⟨(hf.smooth.fderiv_right (by simp)).clm_apply contDiff_const,
    hf.compact.fderiv_apply ℝ v, (tsupport_fderiv_apply_subset ℝ v).trans hf.inside⟩

lemma Test.vanish (hf : Test D f) (hx : x ∉ D) : f x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hf.inside h)

lemma dir_continuous (hD : IsOpen D) (hg : ContDiffOn ℝ 1 g D) (v : E) :
    ContinuousOn (dir v g) D :=
  (hg.continuousOn_fderiv_of_isOpen hD le_rfl).clm_apply continuousOn_const

lemma dir_mul (v : E) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir v (f * g) x = f x * dir v g x + g x * dir v f x := by
  simp [dir, fderiv_mul hf hg]

lemma dir_add (v : E) (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dir v (f + g) x = dir v f x + dir v g x := by
  simp [dir, fderiv_add hf hg]

variable [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma Test.integrable (hf : Test D f) : Integrable f :=
  hf.smooth.continuous.integrable_of_hasCompactSupport hf.compact

lemma Test.integrable_mul (hf : Test D f) (hD : IsOpen D) (hg : ContinuousOn g D) :
    Integrable (fun x => g x * f x) := by
  apply Continuous.integrable_of_hasCompactSupport _ hf.compact.mul_left
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hg.continuousAt (hD.mem_nhds (hf.inside hx))).mul hf.smooth.continuous.continuousAt
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [hy]

variable [FiniteDimensional ℝ E]

/-- Integration by parts in a fixed direction, entirely inside the open set. -/
lemma Test.ibp (hf : Test D f) (hD : IsOpen D) (hg : ContDiffOn ℝ 1 g D) (v : E) :
    (∫ x, g x * Shock.dir v f x) = -(∫ x, Shock.dir v g x * f x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := v)
    (hf.integrable_mul hD (dir_continuous hD hg v))
    ((hf.dir v).integrable_mul hD hg.continuousOn)
    (hf.integrable_mul hD hg.continuousOn)
    (fun _ hx => (hg.contDiffAt (hD.mem_nhds (hf.inside hx))).differentiableAt one_ne_zero)
    (fun x _ => hf.diff x)

lemma Test.integral_dir (hf : Test D f) (v : E) : (∫ x, Shock.dir v f x) = 0 := by
  have hi := (hf.mono (subset_univ _)).ibp isOpen_univ
    (contDiffOn_const (c := (1 : ℝ))) v
  simpa [Shock.dir] using hi

lemma fundamental (hD : IsOpen D) (hg : ContinuousOn g D)
    (h : ∀ f, Test D f → (∫ x, g x * f x) = 0) : ∀ x ∈ D, g x = 0 := by
  have hae := hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.locallyIntegrableOn (μ := volume) hD.measurableSet)
    (fun f h₁ h₂ h₃ => by simpa only [smul_eq_mul, mul_comm (f _) _] using h f ⟨h₁, h₂, h₃⟩)
  exact fun _ hx => Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' hD.measurableSet).mpr hae)
    hD hg (continuousOn_const (c := (0 : ℝ))) hx

end Test

/-!
## Local comparison of scalar distributions

A compact test can be split by a finite number of smooth cutoffs. This allows
local inequalities on nonnegative tests to be used globally. Resolving the
sign by adding a smooth majorant also recovers arbitrary signed tests.
-/

section Localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {D V : Set E} {f g : E → ℝ} {x : E}

/-- Additivity restricted to tests in the given set. -/
def AddOn (D : Set E) (L : (E → ℝ) → ℝ) : Prop :=
  ∀ f g, Test D f → Test D g → L (f + g) = L f + L g

/-- Nonnegativity on nonnegative tests in the given set. -/
def Positive (D : Set E) (L : (E → ℝ) → ℝ) : Prop :=
  ∀ f, Test D f → 0 ≤ f → 0 ≤ L f

variable {L : (E → ℝ) → ℝ}

lemma AddOn.zero (h : AddOn D L) : L 0 = 0 := by
  have he := h 0 0 (Test.zero _) (Test.zero _)
  rw [zero_add] at he
  linarith

lemma AddOn.mono (h : AddOn D L) (hs : V ⊆ D) : AddOn V L :=
  fun f g hf hg => h f g (hf.mono hs) (hg.mono hs)

lemma Positive.mono (h : Positive D L) (hs : V ⊆ D) : Positive V L :=
  fun f hf => h f (hf.mono hs)

variable [FiniteDimensional ℝ E]

lemma cutoff {K : Set E} (hK : IsCompact K) (hD : IsOpen D) (hs : K ⊆ D) :
    ∃ b : E → ℝ, Test D b ∧ (∀ x, b x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, b x = 1 := by
  obtain ⟨V, hc, hi, hv⟩ := exists_compact_between hK hD hs
  obtain ⟨b, hb, hr, he, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) isOpen_interior hK.isClosed hi
  have hbV : tsupport b ⊆ V := by
    rw [tsupport, he]
    exact hc.isClosed.closure_subset_iff.mpr interior_subset
  exact ⟨b, ⟨hb, hc.of_isClosed_subset (isClosed_tsupport _) hbV, hbV.trans hv⟩,
    fun x => hr (mem_range_self x), fun x hx => (hone x).mp hx⟩

/-- Positivity on a neighborhood of each point implies positivity on all tests. -/
theorem positive_of_local (ha : AddOn D L)
    (hl : ∀ x ∈ D, ∃ V, x ∈ V ∧ IsOpen V ∧ V ⊆ D ∧ Positive V L) : Positive D L := by
  classical
  have hchoice (x : D) : ∃ W : Set E, ∃ b : E → ℝ, x.val ∈ W ∧ IsOpen W ∧ Test D b ∧
      (∀ y, b y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ W, b y = 1) ∧
      ∀ f, Test D f → 0 ≤ f → 0 ≤ L (f * b) := by
    obtain ⟨V, hx, hopen, hVD, hp⟩ := hl x x.property
    obtain ⟨K, hc, hi, hk⟩ := exists_compact_between (isCompact_singleton (x := x.val))
      hopen (singleton_subset_iff.mpr hx)
    obtain ⟨b, hb, hb', hone⟩ := cutoff hc hopen hk
    refine ⟨interior K, b, hi (mem_singleton _), isOpen_interior, hb.mono hVD, hb',
      fun y hy => hone y (interior_subset hy), ?_⟩
    intro f hf hf0
    apply hp
    · exact ⟨hf.smooth.mul hb.smooth, hb.compact.mul_left,
        (tsupport_mul_subset_right (f := f)).trans hb.inside⟩
    · exact fun y => mul_nonneg (hf0 y) (hb' y).1
  choose W b hmem hopen hb hb' hone hpos using hchoice
  intro f hf hf0
  obtain ⟨I, hI⟩ := IsCompact.elim_finite_subcover hf.compact W hopen
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hf.inside hx⟩, hmem _⟩)
  induction I using Finset.induction_on generalizing f with
  | empty =>
      have he : f = 0 := by
        funext x
        exact image_eq_zero_of_notMem_tsupport fun hx => by simpa using hI hx
      rw [he, ha.zero]
  | @insert i I _ ih =>
      let g := f * b i
      have hg : Test D g := hf.mul (hb i).smooth
      have hr := hf.sub hg
      have hrest : tsupport (f - g) ⊆ ⋃ j ∈ I, W j := by
        intro x hx
        have hxf : x ∈ tsupport f := by
          rcases (tsupport_sub f g) hx with h | h
          · exact h
          · exact (tsupport_mul_subset_left (f := f) (g := b i)) h
        have hnot : x ∉ W i := by
          intro hm
          refine absurd hx ?_
          apply notMem_tsupport_iff_eventuallyEq.mpr
          filter_upwards [(hopen i).mem_nhds hm] with y hy
          simp [g, hone i y hy]
        obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (hI hxf)
        exact mem_iUnion₂.mpr ⟨j, (Finset.mem_insert.mp hj).resolve_left
          (fun he => hnot (he ▸ hxj)), hxj⟩
      have hn : 0 ≤ f - g := fun x =>
        sub_nonneg.mpr (mul_le_of_le_one_right (hf0 x) (hb' i x).2)
      have hm := ha (f - g) g hr hg
      rw [sub_add_cancel] at hm
      rw [hm]
      exact add_nonneg (ih _ hr hn hrest) (hpos i f hf hf0)

/-- A test is the difference of two nonnegative smooth tests in the same open set. -/
theorem zero_of_nonneg_tests (hD : IsOpen D) (ha : AddOn D L)
    (hz : ∀ f, Test D f → 0 ≤ f → L f = 0) : ∀ f, Test D f → L f = 0 := by
  intro f hf
  obtain ⟨b, hb, hr, hone⟩ := cutoff hf.compact hD hf.inside
  obtain ⟨C, hC⟩ := hf.compact.exists_bound_of_continuous hf.smooth.continuous
  let g := b * (fun _ => C)
  have hg : Test D g := hb.mul contDiff_const
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hg0 : 0 ≤ g := fun x => mul_nonneg (hr x).1 hc
  have hh : 0 ≤ f + g := by
    intro x
    by_cases hx : x ∈ tsupport f
    · simp only [Pi.zero_apply, Pi.add_apply, g, Pi.mul_apply, hone x hx, one_mul]
      have h := hC x
      rw [Real.norm_eq_abs, abs_le] at h
      linarith [h.1]
    · simpa only [Pi.add_apply, image_eq_zero_of_notMem_tsupport hx, zero_add] using hg0 x
  have h := hz (f + g) (hf.add hg) hh
  rw [ha f g hf hg, hz g hg hg0, add_zero] at h
  exact h

end Localization

end

end MathlibExt.Analysis.PDE.Shock
