/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import MathlibExt.Analysis.TwoPhaseSquare.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith

/-!
# The Dirichlet graph and the two-phase energy

Keep both the value and the gradient in global `L²`. In particular, translation acts on the
same spaces before and after restriction to a smaller domain.
-/

open MeasureTheory Set Filter Topology Function Metric InnerProductSpace
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open scoped ContDiff RealInnerProductSpace

noncomputable section
namespace MathlibExt.Analysis.TwoPhaseSquare

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "H" => Lp ℝ 2 (volume : Measure E)
local notation "V" => Lp E 2 (volume : Measure E)

variable {Ω A : Set E} {u : H} {g : V} {v : E → ℝ}

/-- Value-gradient pairs of smooth functions compactly supported in `Ω`, as global `L²` classes. -/
@[expose] public def testPairs (Ω : Set E) : Submodule ℝ (H × V) where
  carrier := {w | ∃ v, IsTestFunctionOn Ω v ∧ w.1 =ᵐ[volume] v ∧ w.2 =ᵐ[volume] gradient v}
  zero_mem' := by
    refine ⟨fun _ => 0, ⟨contDiff_const, HasCompactSupport.zero, by simp⟩,
      Lp.coeFn_zero _ _ _, ?_⟩
    exact (Lp.coeFn_zero E 2 (volume : Measure E)).trans
      (Eventually.of_forall fun x => by simp)
  add_mem' := by
    rintro x y ⟨f, hf, hx, hx'⟩ ⟨k, hk, hy, hy'⟩
    refine ⟨f + k, ⟨hf.1.add hk.1, hf.2.1.add hk.2.1,
      (tsupport_add f k).trans (union_subset hf.2.2 hk.2.2)⟩, ?_, ?_⟩
    · exact (Lp.coeFn_add x.1 y.1).trans (hx.add hy)
    · refine (Lp.coeFn_add x.2 y.2).trans ((hx'.add hy').trans ?_)
      refine Eventually.of_forall fun t => (toDual ℝ E).injective ?_
      rw [Pi.add_apply, map_add, toDual_gradient, toDual_gradient, toDual_gradient,
        fderiv_add (hf.1.differentiable (by simp) t) (hk.1.differentiable (by simp) t)]
  smul_mem' := by
    rintro a x ⟨f, hf, hx, hx'⟩
    refine ⟨a • f, ⟨contDiff_const.smul hf.1,
      hf.2.1.comp_left (g := fun t => a • t) (smul_zero _),
      (tsupport_smul_subset_right (fun _ => a) f).trans hf.2.2⟩, ?_, ?_⟩
    · exact (Lp.coeFn_smul a x.1).trans (hx.const_smul a)
    · refine (Lp.coeFn_smul a x.2).trans ((hx'.const_smul a).trans ?_)
      refine Eventually.of_forall fun t => (toDual ℝ E).injective ?_
      rw [Pi.smul_apply, map_smul, toDual_gradient, toDual_gradient,
        fderiv_const_smul (hf.1.differentiable (by simp) t)]

/-- Closure in the product of the global `L²` spaces of the smooth test pairs on `Ω`. -/
@[expose] public def dirichlet (Ω : Set E) : Submodule ℝ (H × V) :=
  (testPairs Ω).topologicalClosure

/-- Every smooth test function on `Ω` admits global `L²` representatives of its value and
its gradient. -/
public lemma test_lift (hv : IsTestFunctionOn Ω v) :
    ∃ (u : H) (g : V), u =ᵐ[volume] v ∧ g =ᵐ[volume] gradient v := by
  have hu : MemLp v 2 := hv.1.continuous.memLp_of_hasCompactSupport hv.2.1
  have hc : Continuous (gradient v) :=
    (toDual ℝ E).symm.continuous.comp (hv.1.continuous_fderiv (by simp))
  have hg : MemLp (gradient v) 2 := hc.memLp_of_hasCompactSupport
    ((hv.2.1.fderiv ℝ).comp_left (g := (toDual ℝ E).symm) (map_zero _))
  exact ⟨hu.toLp _, hg.toLp _, hu.coeFn_toLp, hg.coeFn_toLp⟩

/-- Every pair in the closed Dirichlet graph on `Ω` is the limit of smooth test pairs. -/
public lemma test_approx (h : (u, g) ∈ dirichlet Ω) :
    ∃ (f : ℕ → H) (G : ℕ → V), (∀ n, (f n, G n) ∈ testPairs Ω) ∧
      Tendsto f atTop (𝓝 u) ∧ Tendsto G atTop (𝓝 g) := by
  obtain ⟨w, hw, ht⟩ := mem_closure_iff_seq_limit.mp
    (show (u, g) ∈ closure (testPairs Ω : Set (H × V)) from h)
  exact ⟨fun i => (w i).1, fun i => (w i).2, hw,
    (continuous_fst.tendsto _).comp ht, (continuous_snd.tendsto _).comp ht⟩

/-- The squared `L²` norm of a scalar class computed using any representative. -/
public lemma mass_eq (hu : u =ᵐ[volume] v) : ‖u‖ ^ 2 = ∫ x, v x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu] with x hx
  rw [Real.inner_apply, hx, sq]

/-- If the class `g` is represented by the gradient of `v`, its squared norm equals the
integral of the squared operator norm of the differential. -/
public lemma gradient_energy (hg : g =ᵐ[volume] gradient v) :
    ‖g‖ ^ 2 = ∫ x, ‖fderiv ℝ v x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hg] with x hx
  rw [real_inner_self_eq_norm_sq, hx, ← toDual_gradient, LinearIsometryEquiv.norm_map]

/-- On a bounded planar set, the values of Dirichlet pairs with unit value norm and bounded
gradient norm have a convergent subsequence in global `L²`. -/
public lemma compact_values (hΩ : Bornology.IsBounded Ω) (f : ℕ → H) (G : ℕ → V)
    (h : ∀ n, (f n, G n) ∈ dirichlet Ω) (hf : ∀ n, ‖f n‖ = 1)
    {M : ℝ} (hG : ∀ n, ‖G n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : H, Tendsto (f ∘ φ) atTop (𝓝 u) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ (n) : 0 < δ n := by unfold δ; positivity
  have hδ' (n) : δ n ≤ 1 := div_le_self zero_le_one (by simp)
  have app (n) : ∃ w ∈ testPairs Ω, dist ((1 / 2 : ℝ) • (f n, G n)) w < δ n / 2 := by
    have hmem := (dirichlet Ω).smul_mem (1 / 2 : ℝ) (h n)
    exact Metric.mem_closure_iff.mp
      (show _ ∈ closure (testPairs Ω : Set (H × V)) from hmem) _ (half_pos (hδ n))
  choose w hw he using app
  have hw' (n) : ∃ v, IsTestFunctionOn Ω v ∧ (w n).1 =ᵐ[volume] v ∧
      (w n).2 =ᵐ[volume] gradient v := hw n
  choose v hv hu hg using hw'
  have h2 n : MemLp (v n) 2 := (hv n).1.continuous.memLp_of_hasCompactSupport (hv n).2.1
  have eu (n) : (h2 n).toLp _ = (w n).1 := Lp.ext ((h2 n).coeFn_toLp.trans (hu n).symm)
  have hd (n) := max_lt_iff.mp (show max (dist ((1 / 2 : ℝ) • f n) (w n).1)
      (dist ((1 / 2 : ℝ) • G n) (w n).2) < δ n / 2 from he n)
  have hnorm (n) : ‖(h2 n).toLp _‖ ≤ 1 := by
    rw [eu]
    have e := norm_sub_norm_le ((w n).1) ((1 / 2 : ℝ) • f n)
    rw [← dist_eq_norm, dist_comm, norm_smul, hf, Real.norm_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 1 / 2)] at e
    linarith [(hd n).1, hδ' n]
  have hb (n) : (∫ x, ‖fderiv ℝ (v n) x‖ ^ 2) ≤ (M / 2 + 1) ^ 2 := by
    rw [← gradient_energy (hg n)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    have e := norm_sub_norm_le ((w n).2) ((1 / 2 : ℝ) • G n)
    rw [← dist_eq_norm, dist_comm, norm_smul, Real.norm_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 1 / 2)] at e
    linarith [(hd n).2, hδ' n, hG n]
  obtain ⟨φ, hφ, hc⟩ := compact_tests hΩ v (fun n => (hv n).1) (fun n => (hv n).2.1)
    (fun n => (subset_tsupport _).trans (hv n).2.2) h2 hnorm _ hb
  simp_rw [eu] at hc
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  have ht : Tendsto (fun n => (1 / 2 : ℝ) • f (φ n)) atTop (𝓝 z) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hd' : Tendsto (fun n => δ (φ n) / 2) atTop (𝓝 0) := by
      simpa only [zero_div, comp_apply] using ((show Tendsto δ atTop (𝓝 0) from
        tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop).div_const 2
    have hu' := hd'.add (tendsto_iff_dist_tendsto_zero.mp hz)
    rw [zero_add] at hu'
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (w (φ n)).1 _).trans
      (add_le_add (hd (φ n)).1.le le_rfl)) hu'
  refine ⟨φ, hφ, (2 : ℝ) • z, ?_⟩
  simpa [smul_smul, Function.comp_def] using ht.const_smul (2 : ℝ)

/-- Cut a square-integrable planar field down to a measurable set, extending by zero. -/
@[expose] public def part (hA : MeasurableSet A) : V →L[ℝ] V := by
  let f (g : V) := ((Lp.memLp g).indicator hA.nullMeasurableSet).toLp _
  have e (g : V) : f g =ᵐ[volume] A.indicator g := MemLp.coeFn_toLp _
  let L : V →ₗ[ℝ] V :=
    { toFun := f
      map_add' := by
        intro g k
        apply Lp.ext
        filter_upwards [e (g + k), e g, e k, Lp.coeFn_add g k, Lp.coeFn_add (f g) (f k)]
          with x hx hg hk h h'
        rw [hx, h', Pi.add_apply, hg, hk]
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx]
          exact h
        · simp [hx]
      map_smul' := by
        intro c g
        apply Lp.ext
        filter_upwards [e (c • g), e g, Lp.coeFn_smul c g, Lp.coeFn_smul c (f g)]
          with x hx hg h h'
        rw [RingHom.id_apply, hx, h', Pi.smul_apply, hg]
        by_cases hx : x ∈ A <;> simp [hx, h] }
  refine L.mkContinuous 1 fun g => ?_
  rw [one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [e g] with x hx
  change ‖f g x‖ ≤ ‖g x‖
  rw [hx]
  exact norm_indicator_le_norm_self _ _

/-- Cutting down to a measurable set agrees almost everywhere with its indicator. -/
public lemma part_ae (hA : MeasurableSet A) (g : V) :
    part hA g =ᵐ[volume] A.indicator g :=
  ((Lp.memLp g).indicator hA.nullMeasurableSet).coeFn_toLp

/-- Cutting down to a measurable set does not increase the `L²` norm. -/
public lemma part_le (hA : MeasurableSet A) (g : V) : ‖part hA g‖ ≤ ‖g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [part_ae hA g] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self _ _

/-- Flux of a field for conductivity `a` on a measurable set and `1` elsewhere. -/
@[expose] public def flux (a : ℝ) (hA : MeasurableSet A) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - (1 - a) • part hA

open Classical in
/-- Almost everywhere the flux multiplies the field by `a` inside the measurable set and by
`1` outside it. -/
public lemma flux_ae (a : ℝ) (hA : MeasurableSet A) (g : V) :
    ∀ᵐ x ∂volume, flux a hA g x = (if x ∈ A then a else 1) • g x := by
  filter_upwards [Lp.coeFn_sub g ((1 - a) • part hA g),
    Lp.coeFn_smul (1 - a) (part hA g), part_ae hA g] with x hx hs hp
  change (g - (1 - a) • part hA g : V) x = _
  rw [hx, Pi.sub_apply, hs, Pi.smul_apply, hp]
  by_cases hx : x ∈ A <;> simp [hx, sub_smul]

/-- Flux for a measurable phase is symmetric in the real `L²` pairing. -/
public lemma flux_symm (a : ℝ) (hA : MeasurableSet A) (g k : V) :
    ⟪flux a hA g, k⟫ = ⟪g, flux a hA k⟫ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [flux_ae a hA g, flux_ae a hA k] with x hg hk
  rw [hg, hk, real_inner_smul_left, real_inner_smul_right]

/-- Energy with conductivity `a` on a measurable set and `1` elsewhere, written using only
unweighted squared norms. -/
public lemma flux_energy (a : ℝ) (hA : MeasurableSet A) (g : V) :
    ⟪flux a hA g, g⟫ = ‖g‖ ^ 2 - (1 - a) * ‖part hA g‖ ^ 2 := by
  have he : ⟪part hA g, g⟫ = ‖part hA g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [part_ae hA g] with x hx
    by_cases h : x ∈ A <;> simp [hx, h]
  change ⟪g - (1 - a) • part hA g, g⟫ = _
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_smul_left, he]

/-- If `a ≤ 1`, the energy of the two-phase field with measurable phase is bounded below
by `a` times its squared `L²` norm. -/
public lemma flux_lower {a : ℝ} (ha : a ≤ 1) (hA : MeasurableSet A) (g : V) :
    a * ‖g‖ ^ 2 ≤ ⟪flux a hA g, g⟫ := by
  rw [flux_energy]
  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (part_le hA g) 2)
    (sub_nonneg.mpr ha)]

end MathlibExt.Analysis.TwoPhaseSquare
