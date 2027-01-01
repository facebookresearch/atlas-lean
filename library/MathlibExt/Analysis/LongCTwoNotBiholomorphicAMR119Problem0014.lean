/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Sheaf.Basic

import MathlibExt.Analysis.Complex.SeveralVariables.LocallyUniformLimit
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A long ℂ² that is not biholomorphic to ℂ²

`everyLongCTwoBiholomorphic_refuted` refutes `everyLongCTwoBiholomorphic` by constructing
a manifold satisfying `IsLongCTwo` from the iterates of one holomorphic embedding.

We linearize a contraction near the origin and extend the inverse coordinates along its
attracting basin. Projecting to the cylinder and twisting gives an embedding that omits
the origin. Analytic discs and the maximum modulus principle show that a bound on the
image of the closed unit bidisc controls the same entire map on the original bidisc.

In the increasing union, a biholomorphism to ℂ² would therefore send the origins of all
stages into one compact ball. Its inverse would put them all in a single stage, although
the origin of the next stage lies outside that stage.

Source: G. Buzzard, J. E. Fornæss, E. A. Gavosto, S. G. Krantz (eds.), The Several Complex Variables
Problem List, arXiv:math/9509202 (1995), Problem 4.3.3. UnsolvedMath record UM-00800218
(`AMR-119-0014`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.LongCTwoNotBiholomorphicAMR119Problem0014Wanted

open scoped Manifold ContDiff

/-- A two-dimensional complex manifold `X` (charts in `ℂ²`) is a long `ℂ²`: it is the union of an
increasing sequence of proper open subsets, each biholomorphic to `ℂ²`. -/
def IsLongCTwo (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℂ (Fin 2)) X] :
    Prop :=
  ∃ U : ℕ → TopologicalSpace.Opens X, Monotone U ∧ (⋃ i, (U i : Set X)) = Set.univ ∧
    ∀ i, U i ≠ ⊤ ∧ Nonempty ((U i) ≃ₘ^∞⟮𝓘(ℂ, EuclideanSpace ℂ (Fin 2)),
      𝓘(ℂ, EuclideanSpace ℂ (Fin 2))⟯ EuclideanSpace ℂ (Fin 2))

/-- SCV Problem List, Problem 4.3.3: every long `ℂ²` is biholomorphic to `ℂ²`. -/
def everyLongCTwoBiholomorphic : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℂ (Fin 2)) X]
    [IsManifold 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ∞ X], IsLongCTwo X →
      Nonempty (X ≃ₘ^∞⟮𝓘(ℂ, EuclideanSpace ℂ (Fin 2)), 𝓘(ℂ, EuclideanSpace ℂ (Fin 2))⟯
        EuclideanSpace ℂ (Fin 2))

noncomputable section

open Set Filter Topology Metric Function MathlibExt.SeveralComplexVariables

local notation "E" => ℂ × ℂ
local notation "V" => EuclideanSpace ℂ (Fin 2)
local notation "J" => 𝓘(ℂ, V)

-- The lift of an automorphism of the cylinder commutes with diagonal periods.
private def shift (x : E) : E :=
  (x.2, x.1 / 4 - 3 / 4 * (Complex.exp x.2 - 1 - x.2))

private def step := shift ∘ shift

private lemma step_smooth : ContDiff ℂ ∞ step := by
  have h : ContDiff ℂ ∞ shift := by unfold shift; fun_prop
  exact h.comp h

private lemma step_inv : ∃ g : E → E, ContDiff ℂ ∞ g ∧ LeftInverse step g ∧
    LeftInverse g step := by
  let u : E → E := fun x => (4 * x.2 + 3 * (Complex.exp x.1 - 1 - x.1), x.1)
  have hu : ContDiff ℂ ∞ u := by unfold u; fun_prop
  have l : LeftInverse shift u := by
    intro x
    ext1 <;> simp [shift, u]
    ring
  have r : LeftInverse u shift := by
    intro x
    ext1 <;> simp [shift, u]
    ring
  exact ⟨u ∘ u, hu.comp hu, l.comp l, r.comp r⟩

private lemma shift_bound (x : E) (hx : ‖x‖ ≤ 1 / 12) :
    ‖(shift x).2 - x.1 / 4‖ ≤ ‖x‖ ^ 2 ∧ ‖shift x‖ ≤ ‖x‖ := by
  have h₁ : ‖x.1‖ ≤ ‖x‖ := le_max_left _ _
  have h₂ : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  have h : ‖(shift x).2 - x.1 / 4‖ ≤ ‖x‖ ^ 2 := by
    simp only [shift, sub_right_comm _ _ (x.1 / 4), sub_self, zero_sub, norm_neg, norm_mul,
      norm_div, Complex.norm_ofNat]
    have he := Complex.norm_exp_sub_one_sub_id_le (show ‖x.2‖ ≤ 1 by linarith)
    nlinarith [norm_nonneg x.2]
  refine ⟨h, max_le h₂ ?_⟩
  have h' := norm_sub_norm_le (shift x).2 (x.1 / 4)
  rw [norm_div, Complex.norm_ofNat] at h'
  nlinarith [norm_nonneg x]

private lemma step_bound (x : E) (hx : ‖x‖ ≤ 1 / 12) :
    ‖step x - (4 : ℂ)⁻¹ • x‖ ≤ ‖x‖ ^ 2 ∧ ‖step x‖ ≤ 1 / 3 * ‖x‖ := by
  obtain ⟨ha, hb⟩ := shift_bound x hx
  have h : ‖step x - (4 : ℂ)⁻¹ • x‖ ≤ ‖x‖ ^ 2 := by
    rw [Prod.norm_def]
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      ← div_eq_inv_mul]
    exact max_le ha ((shift_bound _ (hb.trans hx)).1.trans
      (pow_le_pow_left₀ (norm_nonneg _) hb _))
  have h' := norm_sub_norm_le (step x) ((4 : ℂ)⁻¹ • x)
  rw [norm_smul, norm_inv, Complex.norm_ofNat] at h'
  exact ⟨h, by nlinarith [norm_nonneg x]⟩

private def rescale (n : ℕ) (x : E) := (4 : ℂ) ^ n • step^[n] x

private lemma geometric (x : E) (hx : ‖x‖ ≤ 1 / 12) (n : ℕ) :
    dist (rescale n x) (rescale (n + 1) x) ≤ 4 * ‖x‖ ^ 2 * (4 / 9) ^ n := by
  have b (m : ℕ) : ‖step^[m] x‖ ≤ (1 / 3 : ℝ) ^ m * ‖x‖ ∧ ‖step^[m] x‖ ≤ ‖x‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iterate_succ_apply', pow_succ']
      have h := (step_bound _ (ih.2.trans hx)).2
      constructor <;> nlinarith [norm_nonneg x]
  rw [dist_comm, dist_eq_norm]
  have e : rescale (n + 1) x - rescale n x =
      (4 : ℂ) ^ (n + 1) • (step (step^[n] x) - (4 : ℂ)⁻¹ • step^[n] x) := by
    simp [rescale, iterate_succ_apply', smul_sub, smul_smul, pow_succ]
  rw [e, norm_smul, norm_pow, Complex.norm_ofNat]
  calc
    _ ≤ 4 ^ (n + 1) * ((1 / 3 : ℝ) ^ n * ‖x‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (((step_bound _ ((b n).2.trans hx)).1).trans
        (pow_le_pow_left₀ (norm_nonneg _) (b n).1 _)) (by positivity)
    _ = _ := by
      rw [pow_succ, mul_pow, ← pow_mul, mul_comm n, pow_mul, show (4 / 9 : ℝ) =
        4 * (1 / 3) ^ 2 by norm_num, mul_pow]
      ring

private def lin (x : E) := limUnder atTop (fun n => rescale n x)

private lemma conv (x : E) (hx : ‖x‖ ≤ 1 / 12) :
    Tendsto (fun n => rescale n x) atTop (𝓝 (lin x)) :=
  tendsto_nhds_limUnder (CompleteSpace.complete
    (cauchySeq_of_le_geometric _ _ (by norm_num) (geometric x hx)))

private lemma near_lin (x : E) (hx : ‖x‖ ≤ 1 / 12) (n : ℕ) :
    dist (lin x) (rescale n x) ≤ 8 * ‖x‖ ^ 2 * (4 / 9) ^ n := by
  rw [dist_comm]
  apply (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (geometric x hx) (conv x hx) n).trans
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 4 / 9)]
  linarith [show 0 ≤ ‖x‖ ^ 2 * (4 / 9 : ℝ) ^ n by positivity]

private lemma iter_smooth {f : E → E} (hf : ContDiff ℂ ∞ f) (n : ℕ) :
    ContDiff ℂ ∞ f^[n] := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact ih.comp hf

private lemma lin_smooth : ContDiffAt ℂ ∞ lin 0 := by
  have h : TendstoUniformlyOn rescale lin atTop (ball 0 (1 / 12)) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 4 / 9) (by norm_num)).const_mul 8
    filter_upwards [ht.eventually (gt_mem_nhds (by simpa using he))] with n hn x hx
    rw [mem_ball_zero_iff] at hx
    refine (near_lin x hx.le n).trans_lt (lt_of_le_of_lt ?_ hn)
    exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg x]) (by positivity)
  have hd (n : ℕ) : ContDiff ℂ ∞ (rescale n) :=
    (contDiff_const (c := (4 : ℂ) ^ n)).smul (iter_smooth step_smooth n)
  exact (contDiffOn_of_tendstoLocallyUniformlyOn h.tendstoLocallyUniformlyOn
    (.of_forall fun n => ((hd n).differentiable (by simp)).differentiableOn)
    isOpen_ball).contDiffAt (ball_mem_nhds _ (by norm_num))

private lemma lin_zero : lin 0 = 0 := by
  have h := near_lin 0 (by norm_num) 0
  simpa [rescale] using h

private lemma lin_deriv :
    HasFDerivAt lin (ContinuousLinearEquiv.refl ℂ E).toContinuousLinearMap 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [ball_mem_nhds (0 : E) (by positivity : 0 < min (1 / 12) (c / 8))] with x hx
  rw [mem_ball_zero_iff, lt_min_iff] at hx
  have h := near_lin x hx.1.le 0
  simp [rescale, dist_eq_norm] at h
  simp [lin_zero]
  nlinarith [norm_nonneg x]

private lemma lin_step {x : E} (hx : ‖x‖ ≤ 1 / 12) :
    lin (step x) = (4 : ℂ)⁻¹ • lin x := by
  refine tendsto_nhds_unique (conv _ (by nlinarith [(step_bound x hx).2])) ?_
  have h := (tendsto_add_atTop_iff_nat 1).mpr (conv x hx)
  convert h.const_smul (4 : ℂ)⁻¹ using 1
  ext n : 1
  simp [rescale, iterate_succ_apply, pow_succ', smul_smul]

private structure Regular (f : E → E) : Prop where
  inj : Injective f
  smooth : ContDiff ℂ ∞ f
  localInv : ∀ x, ∃ g : E → E, ContDiffAt ℂ ∞ g (f x) ∧ ∀ᶠ y in 𝓝 (f x), f (g y) = y

private lemma Regular.extend {f h : E → E} (hf : Regular f) (hh : ContDiff ℂ ∞ h)
    (hi : InjOn h (range f)) (hl : ∀ x, ∃ g : E → E, ContDiffAt ℂ ∞ g (h (f x)) ∧
      g (h (f x)) = f x ∧ ∀ᶠ y in 𝓝 (h (f x)), h (g y) = y) :
    Regular (h ∘ f) := by
  refine ⟨fun x y e => hf.inj (hi (mem_range_self x) (mem_range_self y) e),
    hh.comp hf.smooth, fun x => ?_⟩
  obtain ⟨g, hg, he, hr⟩ := hl x
  obtain ⟨u, hu, hl'⟩ := hf.localInv x
  rw [← he] at hu hl'
  refine ⟨u ∘ g, hu.comp _ hg, ?_⟩
  filter_upwards [hr, hg.continuousAt.eventually hl'] with y hy hy'
  simp only [comp_apply, hy', hy]

private lemma Regular.openMap {f : E → E} (hf : Regular f) : IsOpenMap f := by
  apply isOpenMap_iff_nhds_le.mpr
  intro x
  obtain ⟨u, hu, he⟩ := hf.localInv x
  have e : u (f x) = x := hf.inj he.self_of_nhds
  have ht := hu.continuousAt
  rw [ContinuousAt, e] at ht
  intro s hs
  filter_upwards [ht.eventually hs, he] with y hy ey
  exact ey ▸ (show f (u y) ∈ s from hy)

private lemma local_chart :
    ∃ (u : E → E) (r : ℝ), 0 < r ∧ r ≤ 1 / 12 ∧
      (∀ x ∈ ball (0 : E) r, u (lin x) = x ∧ ContDiffAt ℂ ∞ lin x) ∧
      ∀ᶠ y in 𝓝 (0 : E), lin (u y) = y ∧ u y ∈ ball (0 : E) r ∧ ContDiffAt ℂ ∞ u y := by
  have h : ContDiffAt ℂ ω lin 0 := by
    have hd := (lin_smooth.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
    obtain ⟨s, hs, ho, h0⟩ := _root_.mem_nhds_iff.mp hd
    have hd' : DifferentiableOn ℂ lin s := by
      intro x hx
      have h1 : ContDiffAt ℂ 1 lin x := hs hx
      exact (h1.differentiableAt (by simp)).differentiableWithinAt
    exact (analyticOnNhd_of_differentiableOn ho hd' 0 h0).contDiffAt
  let u := h.localInverse lin_deriv (by simp)
  have hl : ∀ᶠ x in 𝓝 (0 : E), u (lin x) = x :=
    (h.hasStrictFDerivAt lin_deriv (by simp)).eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (lin 0), lin (u y) = y :=
    (h.hasStrictFDerivAt lin_deriv (by simp)).eventually_right_inverse
  have hu : ContDiffAt ℂ ω u (lin 0) := h.to_localInverse lin_deriv (by simp)
  have e := hl.self_of_nhds
  rw [lin_zero] at hu hr e
  obtain ⟨r, hp, hsub⟩ := Metric.mem_nhds_iff.mp (hl.and (h.eventually (by simp)))
  let b := min r (1 / 12)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨u, b, hb, min_le_right _ _, fun x hx => ?_, ?_⟩
  · obtain ⟨ha, hd⟩ := hsub (ball_subset_ball (min_le_left _ _) hx)
    exact ⟨ha, hd.of_le (by simp)⟩
  · have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [e] using hu.continuousAt.tendsto
    filter_upwards [hr, ht (ball_mem_nhds _ hb), hu.eventually (by simp)] with y hy hy' hy''
    exact ⟨hy, hy', hy''.of_le (by simp)⟩

private def coord (n : ℕ) (y : E) := (4 : ℂ) ^ n • lin (step^[n] y)

private lemma stable {r : ℝ} (hr : r ≤ 1 / 12) {n : ℕ} {y : E}
    (h : step^[n] y ∈ ball (0 : E) r) :
    ∀ᶠ m in atTop, step^[m] y ∈ ball (0 : E) r ∧ coord m y = coord n y := by
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨h, rfl⟩
  | succ m _ ih =>
    have a := mem_ball_zero_iff.mp ih.1
    have b := a.le.trans hr
    rw [iterate_succ_apply']
    refine ⟨mem_ball_zero_iff.mpr (by nlinarith [(step_bound _ b).2, norm_nonneg (step^[m] y)]),
      Eq.trans ?_ ih.2⟩
    simp [coord, iterate_succ_apply', lin_step b, smul_smul, pow_succ]

-- Extend the inverse linearizing map by the inverse dynamics.
private lemma basin_map :
    ∃ p : E → E, Regular p ∧ p 0 = 0 ∧ ∀ x, Tendsto (fun n => step^[n] (p x)) atTop (𝓝 0) := by
  obtain ⟨u, r, hp, hr, hl, hu⟩ := local_chart
  obtain ⟨g, hg, hsg, hgs⟩ := step_inv
  let d (n : ℕ) (x : E) := ((4 : ℂ) ^ n)⁻¹ • x
  let a (n : ℕ) (x : E) := g^[n] (u (d n x))
  have hd (x : E) : Tendsto (fun n => d n x) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
      (show ‖(4 : ℂ)⁻¹‖ < 1 by rw [norm_inv, Complex.norm_ofNat]; norm_num)).smul
        (tendsto_const_nhds (x := x))
    simpa [d, inv_pow] using ht
  have ex (x : E) : ∃ y, ∀ᶠ n in atTop, step^[n] y ∈ ball (0 : E) r ∧ coord n y = x := by
    obtain ⟨n, he, hb, -⟩ := ((hd x).eventually hu).exists
    refine ⟨a n x, ?_⟩
    have h : step^[n] (a n x) = u (d n x) := hsg.iterate n _
    filter_upwards [stable hr (n := n) (y := a n x) (h.symm ▸ hb)] with m hm
    exact ⟨hm.1, hm.2.trans (by simp [coord, h, he, d, smul_inv_smul₀])⟩
  choose p h using ex
  have formula (n : ℕ) (y : E) (hy : step^[n] y ∈ ball (0 : E) r) : p (coord n y) = y := by
    obtain ⟨m, ⟨hb, he⟩, hb', he'⟩ := ((stable hr hy).and (h (coord n y))).exists
    have e : coord m (p (coord n y)) = coord m y := he'.trans he.symm
    have eq := congrArg (fun z : E => ((4 : ℂ) ^ m)⁻¹ • z) e
    simp only [coord, inv_smul_smul₀ (show (4 : ℂ) ^ m ≠ 0 by simp)] at eq
    exact (hgs.iterate m).injective
      (((hl _ hb').1.symm.trans (congrArg u eq)).trans (hl _ hb).1)
  have inj : Injective p := by
    intro x y e
    obtain ⟨n, ⟨-, hx⟩, -, hy⟩ := ((h x).and (h y)).exists
    rw [← hx, ← hy, e]
  have pa (x : E) (n : ℕ) (he : lin (u (d n x)) = d n x)
      (hb : u (d n x) ∈ ball (0 : E) r) : p x = a n x := by
    have hs : step^[n] (a n x) = u (d n x) := hsg.iterate n _
    have hc : coord n (a n x) = x := by simp [coord, hs, he, d, smul_inv_smul₀]
    exact (congrArg p hc.symm).trans (formula n _ (hs.symm ▸ hb))
  refine ⟨p, ⟨inj, contDiff_iff_contDiffAt.mpr fun x => ?_, fun x => ?_⟩, ?_, fun x => ?_⟩
  · obtain ⟨n, hn⟩ := ((hd x).eventually (eventually_eventually_nhds.mpr hu)).exists
    have hd' : ContDiff ℂ ∞ (d n) := by unfold d; fun_prop
    have hs := (iter_smooth hg n).contDiffAt.comp x
      (hn.self_of_nhds.2.2.comp x hd'.contDiffAt)
    apply hs.congr_of_eventuallyEq
    filter_upwards [hd'.continuous.continuousAt.eventually hn] with z hz
    exact pa z n hz.1 hz.2.1
  · obtain ⟨n, hb, -⟩ := (h x).exists
    have hs := iter_smooth step_smooth n
    refine ⟨coord n, ?_, ?_⟩
    · exact (contDiffAt_const (c := (4 : ℂ) ^ n)).smul
        ((hl _ hb).2.comp _ hs.contDiffAt)
    · filter_upwards [hs.continuous.continuousAt (isOpen_ball.mem_nhds hb)] with y hy
      exact formula n y hy
  · simpa [coord, lin_zero] using formula 0 0 (mem_ball_self hp)
  · have h0 := (hl 0 (mem_ball_self hp)).1
    rw [lin_zero] at h0
    have ht : Tendsto u (𝓝 0) (𝓝 0) := by
      simpa only [h0] using hu.self_of_nhds.2.2.continuousAt.tendsto
    apply (ht.comp (hd x)).congr'
    filter_upwards [h x] with n hn
    change u (d n x) = _
    conv_lhs => rw [← hn.2]
    simp [d, coord, inv_smul_smul₀, (hl _ hn.1).1]

private def cover (x : E) : E := (Complex.exp x.1, x.2 - x.1)

private lemma period (d : ℂ) (hd : Complex.exp d = 1) (x : E) :
    shift (x + (d, d)) = shift x + (d, d) := by
  ext1 <;> simp [shift, Complex.exp_add, hd]
  ring

private lemma cylinder : ∃ f : E → E, Regular f ∧ f 0 = (1, 0) ∧ ∀ x, (f x).1 ≠ 0 := by
  obtain ⟨p, hp, h0, ht⟩ := basin_map
  refine ⟨cover ∘ p, hp.extend (by unfold cover; fun_prop) ?_ ?_,
    by simp [cover, h0], fun x => Complex.exp_ne_zero _⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    obtain ⟨he, hw⟩ := Prod.mk.inj e
    let d := (p x).1 - (p y).1
    have hd : Complex.exp d = 1 := by
      rw [show d = _ from rfl, Complex.exp_sub, he, div_self (Complex.exp_ne_zero _)]
    have h (n : ℕ) : step^[n] (p x) = step^[n] (p y) + (d, d) := by
      induction n with
      | zero =>
        ext1
        · simp [d]
        · simp only [iterate_zero_apply, Prod.snd_add, d]
          linear_combination hw
      | succ n ih =>
        rw [iterate_succ_apply', ih, iterate_succ_apply' step n (p y)]
        exact (congrArg shift (period d hd _)).trans (period d hd _)
    have heq : (0 : E) = 0 + (d, d) := tendsto_nhds_unique (ht x)
      (((ht y).add_const (d, d)).congr (fun n => (h n).symm))
    rw [zero_add] at heq
    simpa [← heq] using h 0
  · intro x
    let a := Complex.exp (p x).1
    let l := fun y : E => (p x).1 + Complex.log (y.1 / a)
    have ha : a ≠ 0 := Complex.exp_ne_zero _
    have hm : (cover (p x)).1 / a ∈ Complex.slitPlane := by
      change a / a ∈ _
      rw [div_self ha]
      exact Complex.one_mem_slitPlane
    have hl : ContDiffAt ℂ ∞ l (cover (p x)) :=
      contDiffAt_const.add ((Complex.contDiffAt_log hm).comp _ (f := fun y : E => y.1 / a)
        (by fun_prop))
    refine ⟨fun y => (l y, y.2 + l y), hl.prodMk (contDiffAt_snd.add hl), ?_, ?_⟩
    · have e : l (cover (p x)) = (p x).1 := by
        change (p x).1 + Complex.log (a / a) = _
        simp [ha]
      simp only [e]
      simp [cover]
    · filter_upwards [(continuous_fst.continuousAt.eventually (eventually_ne_nhds ha) :
        ∀ᶠ y : E in 𝓝 (cover (p x)), y.1 ≠ 0)] with y hy
      ext1
      · change Complex.exp (l y) = _
        rw [show l y = _ from rfl, Complex.exp_add, Complex.exp_log (div_ne_zero hy ha)]
        change a * (y.1 / a) = _
        field_simp
      · simp [cover]

private def spiral (k : ℕ) (s t : ℂ) : E :=
  (s * Complex.exp t, (s * Complex.exp t) ^ k * t)

private lemma twist {f : E → E} (hf : Regular f) (hn : ∀ x, (f x).1 ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (k : ℕ) :
    Regular (fun x => spiral k (f x).1 ((f x).2 / c)) := by
  let h (x : E) := spiral k x.1 (x.2 / c)
  let t (y : E) := y.2 / y.1 ^ k
  let g (y : E) := (y.1 / Complex.exp (t y), t y * c)
  have inv (x : E) : g (h (f x)) = f x := by
    have e : t (h (f x)) = (f x).2 / c := by
      simp [h, t, spiral, hn, Complex.exp_ne_zero]
    simp only [g, e]
    simp [h, spiral, hc, Complex.exp_ne_zero]
  apply hf.extend (h := h) (by unfold h spiral; fun_prop)
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
    exact (inv x).symm.trans ((congrArg g e).trans (inv y))
  · intro x
    have he : (h (f x)).1 ≠ 0 := mul_ne_zero (hn _) (Complex.exp_ne_zero _)
    have ht : ContDiffAt ℂ ∞ t (h (f x)) := by unfold t; fun_prop (disch := simp [he])
    refine ⟨g, ?_, inv x, ?_⟩
    · unfold g
      fun_prop (disch := simp [Complex.exp_ne_zero])
    · filter_upwards [(continuous_fst.continuousAt.eventually (eventually_ne_nhds he) :
        ∀ᶠ y : E in 𝓝 (h (f x)), y.1 ≠ 0)] with y hy
      simp [g, h, spiral, t, hc, Complex.exp_ne_zero, mul_div_cancel₀ _ (pow_ne_zero k hy)]

-- The real part of this polynomial is negative on the long arc of the unit circle.
private def bend (u : ℂ) := u + u ^ 2 / 4

private lemma bend_est {u : ℂ} (hu : ‖u‖ = 1) :
    ‖bend u‖ ≤ 2 ∧ (u.re ≤ 1 / 8 → (bend u).re ≤ -(1 / 16)) := by
  constructor
  · apply (norm_add_le _ _).trans
    rw [norm_div, norm_pow, hu, Complex.norm_ofNat]
    norm_num
  · intro hx
    have he := Complex.normSq_eq_norm_sq u
    rw [hu, Complex.normSq_apply] at he
    have h := (Complex.abs_re_le_norm u).trans hu.le
    rw [bend, Complex.add_re, div_eq_mul_inv, pow_two, Complex.mul_re]
    norm_num [Complex.mul_re]
    nlinarith [(abs_le.mp h).1]

private def disc (b L : ℝ) (k : ℕ) (z w u : ℂ) : E :=
  let Z := z * Complex.exp (b * bend u)
  let t := Complex.log z + (w - Complex.log z) * Complex.exp (-↑L * u)
  (Z, Z ^ k * t)

private lemma disc_zero (b L : ℝ) (k : ℕ) (z w : ℂ) (hz : ‖z‖ = 1) :
    disc b L k z (w / z ^ k) 0 = (z, w) := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; simp)
  simp [disc, bend, mul_div_cancel₀ _ (pow_ne_zero k hn)]

private lemma log_bound {z : ℂ} (hz : ‖z‖ = 1) : ‖Complex.log z‖ ≤ 4 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.log_re, hz, Real.log_one, abs_zero, zero_add, Complex.log_im]
  exact (Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le

private lemma disc_bounds {b L : ℝ} {k : ℕ} (hb : 0 < b) (hL : 0 < L)
    (hk : 32 * L ≤ k * b) (hs : 9 * Real.exp (-(L / 8)) < 1)
    {z w u : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ = 1) :
    (u.re ≤ 1 / 8 ∧ ‖disc b L k z w u‖ ≤ 1) ∨
    ∃ a t : ℂ, ‖a‖ ≤ 2 * b + 5 * Real.exp (-(L / 8)) ∧ ‖t‖ ≤ 5 ∧
      disc b L k z w u = spiral k (Complex.exp a) t := by
  let Z := z * Complex.exp (b * bend u)
  let v := (w - Complex.log z) * Complex.exp (-↑L * u)
  have hv : ‖v‖ ≤ 5 * Real.exp (-L * u.re) := by
    simp only [v, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_right (by linarith [norm_sub_le w (Complex.log z), log_bound hz])
      (Real.exp_pos _).le
  by_cases hx : u.re ≤ 1 / 8
  · have hZ : ‖Z‖ = Real.exp (b * (bend u).re) := by
      simp [Z, Complex.norm_exp, hz]
    have hq := (bend_est hu).2 hx
    have h₁ : ‖Z‖ ≤ 1 := by
      rw [hZ, Real.exp_le_one_iff]
      nlinarith
    have h₂ : ‖Complex.log z + v‖ ≤ 9 * Real.exp L := by
      have hu' := (Complex.abs_re_le_norm u).trans hu.le
      have hm : Real.exp (-L * u.re) ≤ Real.exp L := by
        rw [Real.exp_le_exp]
        nlinarith [(abs_le.mp hu').1]
      linarith [norm_add_le (Complex.log z) v, log_bound hz, Real.one_le_exp hL.le]
    refine Or.inl ⟨hx, max_le h₁ ?_⟩
    change ‖Z ^ k * (Complex.log z + v)‖ ≤ 1
    rw [norm_mul, norm_pow]
    apply (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (norm_nonneg Z) k)).trans
    rw [hZ, ← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    apply le_trans _ hs.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    rw [Real.exp_le_exp, ← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ (k : ℝ) * b by positivity)]
  · have hv' : ‖v‖ ≤ 5 * Real.exp (-(L / 8)) := by
      apply hv.trans
      gcongr
      nlinarith
    refine Or.inr ⟨b * bend u - v, Complex.log z + v, ?_, ?_, ?_⟩
    · apply (norm_sub_le _ _).trans
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb]
      nlinarith [(bend_est hu).1]
    · linarith [norm_add_le (Complex.log z) v, log_bound hz, Real.exp_pos (-(L / 8))]
    · have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; simp)
      have he : Complex.exp (b * bend u - v) * Complex.exp (Complex.log z + v) = Z := by
        rw [← Complex.exp_add, show (b : ℂ) * bend u - v + (Complex.log z + v) =
          Complex.log z + b * bend u by ring, Complex.exp_add, Complex.exp_log hn]
      unfold spiral
      rw [he]
      rfl

private lemma transfer {b L : ℝ} {k : ℕ} (hb : 0 < b) (hL : 0 < L)
    (hk : 32 * L ≤ k * b) (hs : 9 * Real.exp (-(L / 8)) < 1)
    {F : E → V} (hf : Differentiable ℂ F) {C : ℝ}
    (hc : ∀ a t : ℂ, ‖a‖ ≤ 2 * b + 5 * Real.exp (-(L / 8)) → ‖t‖ ≤ 5 →
      ‖F (spiral k (Complex.exp a) t)‖ ≤ C) :
    ∀ x : E, ‖x‖ ≤ 1 → ‖F x‖ ≤ C := by
  obtain ⟨⟨z₀, w⟩, hw, hm⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hf.continuous.norm.continuousOn
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hw
  have hg : Differentiable ℂ (fun z : ℂ => F (z, w)) := hf.comp (by fun_prop :
    Differentiable ℂ (fun z : ℂ => (z, w)))
  obtain ⟨z, hz, hz'⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (isBounded_ball (x := (0 : ℂ)) (r := 1)) (nonempty_ball.mpr zero_lt_one) hg.diffContOnCl
  rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hz
  rw [closure_ball _ one_ne_zero] at hz'
  have hmax (x : E) (hx : ‖x‖ ≤ 1) : ‖F x‖ ≤ ‖F (z, w)‖ :=
    (hm (mem_closedBall_zero_iff.mpr hx)).trans (hz' (mem_closedBall_zero_iff.mpr hw.1))
  intro x hx
  apply (hmax x hx).trans
  by_contra! hn
  let D := disc b L k z (w / z ^ k)
  have hD : Differentiable ℂ D := by unfold D disc bend; fun_prop
  have h0 : D 0 = (z, w) := disc_zero _ _ _ _ _ hz
  have hbound (u : ℂ) (hu : ‖u‖ = 1) :
      (u.re ≤ 1 / 8 ∧ ‖D u‖ ≤ 1) ∨ ‖F (D u)‖ ≤ C := by
    have hw' : ‖w / z ^ k‖ ≤ 1 := by simpa [norm_div, norm_pow, hz] using hw.2
    rcases disc_bounds hb hL hk hs hz hw' hu with h | ⟨a, t, ha, ht, he⟩
    · exact .inl h
    · exact .inr (by unfold D; rw [he]; exact hc a t ha ht)
  have hM : IsMaxOn (norm ∘ (F ∘ D)) (ball 0 1) 0 := by
    intro u hu
    simp only [comp_apply, h0]
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hf.comp hD).diffContOnCl _ (subset_closure hu)
    intro v hv
    rw [frontier_ball _ one_ne_zero, mem_sphere_zero_iff_norm] at hv
    exact (hbound v hv).elim (fun h => hmax _ h.2) (fun h => h.trans hn.le)
  have he := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
    (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (hf.comp hD).diffContOnCl
    (mem_ball_self zero_lt_one) hM
  have eq : F (D 1) = F (D 0) := he (by simp [closure_ball _ one_ne_zero])
  have ht := (hbound 1 (norm_one)).resolve_left (by norm_num)
  rw [eq, h0] at ht
  exact hn.not_ge ht

-- One fixed embedding suffices at all stages of the increasing union.
private def Propagates (f : E → E) : Prop :=
  ∀ (F : E → V), Differentiable ℂ F → ∀ C : ℝ,
    (∀ x : E, ‖x‖ ≤ 1 → ‖F (f x)‖ ≤ C) → ∀ x : E, ‖x‖ ≤ 1 → ‖F x‖ ≤ C

private lemma embedding : ∃ f : E → E, Regular f ∧ 0 ∉ range f ∧ Propagates f := by
  obtain ⟨p, hp, he, hn⟩ := cylinder
  have hN : p '' ball 0 1 ∈ 𝓝 ((1, 0) : E) :=
    (hp.openMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self zero_lt_one, he⟩
  have hc : Continuous (fun x : E => (Complex.exp x.1, x.2)) := by fun_prop
  have hv := hc.continuousAt (x := (0 : E))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (hv (by simpa using hN : p '' ball 0 1 ∈ 𝓝 (Complex.exp (0 : E).1, (0 : E).2)))
  have ht : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  obtain ⟨D, hD, h₁, h₂⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 9 by norm_num))).and
      (ht.eventually (gt_mem_nhds (show (0 : ℝ) < r / 10 by positivity))))).exists
  let L := 8 * D
  let b := r / 8
  let c : ℂ := ↑(r / 10)
  have hb : 0 < b := by unfold b; positivity
  have hc' : c ≠ 0 := by unfold c; exact_mod_cast (by positivity : r / 10 ≠ 0)
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (32 * L / b)
  let f (x : E) := spiral k (p x).1 ((p x).2 / c)
  refine ⟨f, twist hp hn hc' k, ?_, ?_⟩
  · rintro ⟨x, hx⟩
    exact mul_ne_zero (hn x) (Complex.exp_ne_zero ((p x).2 / c)) (congrArg Prod.fst hx)
  · intro F hF C hC
    have e : L / 8 = D := by unfold L; ring
    apply transfer hb hL ((div_lt_iff₀ hb).mp hk).le (by rw [e]; linarith)
      hF
    intro a t ha ht'
    have hm : (a, t * c) ∈ ball (0 : E) r := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      constructor
      · rw [e] at ha
        unfold b at ha
        linarith
      · rw [norm_mul, show ‖c‖ = r / 10 by
          simp [c, Real.norm_eq_abs, hr.le]]
        nlinarith
    obtain ⟨x, hx, hx'⟩ := hsub hm
    change p x = (Complex.exp a, t * c) at hx'
    have h := hC x (mem_ball_zero_iff.mp hx).le
    simpa only [f, hx', mul_div_cancel_right₀ _ hc'] using h

private lemma Regular.iterate {f : E → E} (hf : Regular f) (n : ℕ) :
    Regular f^[n] := by
  induction n with
  | zero => exact ⟨injective_id, contDiff_id, fun _ => ⟨id, contDiffAt_id, .of_forall fun _ => rfl⟩⟩
  | succ n ih =>
    rw [iterate_succ']
    apply ih.extend hf.smooth hf.inj.injOn
    intro x
    obtain ⟨g, hg, he⟩ := hf.localInv (f^[n] x)
    exact ⟨g, hg, hf.inj he.self_of_nhds, he⟩

private structure Tower (f : E → E) (X : Type) where
  j : ℕ → E → X
  inj : ∀ n, Injective (j n)
  next : ∀ n x, j (n + 1) (f x) = j n x
  covers : ∀ y, ∃ n, y ∈ range (j n)

private lemma tower_exists {f : E → E} (hf : Regular f) :
    ∃ X : Type, Nonempty (Tower f X) := by
  let a (n : ℕ) (x : E) : Germ (atTop : Filter ℕ) E :=
    ↑(fun m : ℕ => f^[m - n] x)
  let X := {y : Germ (atTop : Filter ℕ) E // ∃ n, y ∈ range (a n)}
  let j (n : ℕ) (x : E) : X := ⟨a n x, n, mem_range_self x⟩
  refine ⟨X, ⟨⟨j, ?_, ?_, ?_⟩⟩⟩
  · intro n x y h
    have h' : a n x = a n y := congrArg Subtype.val h
    obtain ⟨m, hm⟩ := (Germ.coe_eq.mp h').exists
    exact (hf.iterate (m - n)).inj hm
  · intro n x
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [eventually_gt_atTop n] with m hm
    rw [← iterate_succ_apply, show (m - (n + 1)).succ = m - n by omega]
  · rintro ⟨y, n, x, rfl⟩
    exact ⟨n, x, rfl⟩

private def model : E ≃L[ℂ] V :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod])

namespace Tower

variable {f : E → E} {X : Type}

private lemma advance (T : Tower f X) (n m : ℕ) (x : E) : T.j (n + m) (f^[m] x) = T.j n x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.add_succ, iterate_succ_apply', T.next, ih]

private def chart (T : Tower f X) (n : ℕ) : PartialEquiv X V where
  toFun x := model (invFun (T.j n) x)
  invFun v := T.j n (model.symm v)
  source := range (T.j n)
  target := univ
  map_source' _ _ := trivial
  map_target' _ _ := mem_range_self _
  left_inv' := by
    rintro _ ⟨x, rfl⟩
    simp [leftInverse_invFun (T.inj n) _]
  right_inv' v _ := by simp [leftInverse_invFun (T.inj n) _]

-- In the common stage n + m, invert the map from stage m locally.
private lemma transition (T : Tower f X) (hf : Regular f) (n m : ℕ) :
    IsOpen ((T.chart n).symm.trans (T.chart m)).source ∧
    ContDiffOn ℂ ∞ ((T.chart n).symm.trans (T.chart m))
      ((T.chart n).symm.trans (T.chart m)).source := by
  let q := (T.chart n).symm.trans (T.chart m)
  have localForm (v : V) (hv : v ∈ q.source) :
      q.source ∈ 𝓝 v ∧ ContDiffAt ℂ ∞ q v := by
    obtain ⟨x, hx⟩ : T.j n (model.symm v) ∈ range (T.j m) := hv.2
    let a (w : V) := f^[m] (model.symm w)
    have eq : a v = f^[n] x := by
      apply T.inj (n + m)
      unfold a
      rw [T.advance, add_comm, T.advance, hx]
    have ha : ContDiff ℂ ∞ a := (hf.iterate m).smooth.comp model.symm.contDiff
    obtain ⟨g, hg, hl⟩ := (hf.iterate n).localInv x
    rw [← eq] at hg hl
    have h : ∀ᶠ w in 𝓝 v, T.j m (g (a w)) = T.j n (model.symm w) := by
      filter_upwards [ha.continuous.continuousAt.eventually hl] with w hw
      rw [← T.advance m n, hw, add_comm]
      exact T.advance _ _ _
    refine ⟨?_, (model.contDiff.contDiffAt.comp v (hg.comp v ha.contDiffAt)).congr_of_eventuallyEq
      ?_⟩
    · filter_upwards [h] with w hw
      exact ⟨trivial, g (a w), hw⟩
    · filter_upwards [h] with w hw
      change model (invFun (T.j m) (T.j n (model.symm w))) = model (g (a w))
      rw [← hw, leftInverse_invFun (T.inj m) _]
  exact ⟨isOpen_iff_mem_nhds.mpr fun v hv => (localForm v hv).1,
    fun v hv => (localForm v hv).2.contDiffWithinAt⟩

private def core (T : Tower f X) (hf : Regular f) : ChartedSpaceCore V X where
  atlas := range T.chart
  chartAt x := T.chart (T.covers x).choose
  mem_chart_source x := (T.covers x).choose_spec
  chart_mem_atlas _ := mem_range_self _
  open_source := by
    rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
    exact (T.transition hf n m).1
  continuousOn_toFun := by
    rintro _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
    exact (T.transition hf n m).2.continuousOn

private lemma manifold (T : Tower f X) (hf : Regular f) :
    let _topo := (T.core hf).toTopologicalSpace
    let _charts := (T.core hf).toChartedSpace
    IsManifold J ∞ X := by
  let _topo := (T.core hf).toTopologicalSpace
  let _charts := (T.core hf).toChartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := mem_iUnion₂.mp he
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := mem_iUnion₂.mp he'
  rw [mem_singleton_iff] at hn hm
  subst e e'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, preimage_id,
    inter_univ, id_comp, comp_id]
  exact (T.transition hf n m).2

private lemma increasing (T : Tower f X) : Monotone (fun n => range (T.j n)) := by
  apply monotone_nat_of_le_succ
  rintro n _ ⟨x, rfl⟩
  exact ⟨f x, T.next n x⟩

private lemma proper (T : Tower f X) (h0 : 0 ∉ range f) (n : ℕ) :
    T.j (n + 1) 0 ∉ range (T.j n) := by
  rintro ⟨x, hx⟩
  exact h0 ⟨x, T.inj _ ((T.next n x).trans hx)⟩

private lemma obstruction (T : Tower f X) (h0 : 0 ∉ range f) (hp : Propagates f)
    [TopologicalSpace X] [ChartedSpace V X] [IsManifold J ∞ X]
    (ho : ∀ n, IsOpen (range (T.j n)))
    (hs : ∀ n, ContMDiff 𝓘(ℂ, E) J ∞ (T.j n)) (e : X ≃ₘ⟮J, J⟯ V) : False := by
  let F (n : ℕ) := e ∘ T.j n
  have hF (n : ℕ) : ContDiff ℂ ∞ (F n) := contMDiff_iff_contDiff.mp
    (e.contMDiff.comp (hs n))
  obtain ⟨w, _, hm⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ (hF 0).continuous.norm.continuousOn
  let C := ‖F 0 w‖
  have h (n : ℕ) (x : E) (hx : ‖x‖ ≤ 1) : ‖F n x‖ ≤ C := by
    induction n generalizing x with
    | zero => exact hm (mem_closedBall_zero_iff.mpr hx)
    | succ n ih =>
      apply hp _ ((hF _).differentiable (by simp)) C _ x hx
      intro y hy
      simpa only [F, comp_apply, T.next] using ih y hy
  have hc := (isCompact_closedBall (0 : V) C).image e.symm.continuous
  obtain ⟨n, hn⟩ := hc.elim_directed_cover (fun n => range (T.j n)) ho
    (fun y _ => mem_iUnion.mpr (T.covers y)) T.increasing.directed_le
  apply T.proper h0 n
  exact hn ⟨F (n + 1) 0, mem_closedBall_zero_iff.mpr (h _ 0 (by simp)),
    e.symm_apply_apply _⟩

private lemma refute (T : Tower f X) (hf : Regular f) (h0 : 0 ∉ range f)
    (hp : Propagates f) : ¬ everyLongCTwoBiholomorphic := by
  let _topo := (T.core hf).toTopologicalSpace
  let _charts := (T.core hf).toChartedSpace
  have manifoldX := T.manifold hf
  let q (n : ℕ) := (T.core hf).openPartialHomeomorph (T.chart n) (mem_range_self n)
  have hq (n : ℕ) : q n ∈ IsManifold.maximalAtlas J ∞ X :=
    IsManifold.subset_maximalAtlas (mem_iUnion₂.mpr ⟨T.chart n, mem_range_self n, rfl⟩)
  have ho (n : ℕ) : IsOpen (range (T.j n)) := (q n).open_source
  have hs (n : ℕ) : ContMDiff J J ∞ (q n).symm := by
    have hd := contMDiffOn_symm_of_mem_maximalAtlas (hq n)
    change ContMDiffOn J J ∞ (q n).symm univ at hd
    exact contMDiffOn_univ.mp hd
  let U (n : ℕ) : TopologicalSpace.Opens X := ⟨range (T.j n), ho n⟩
  have hlong : IsLongCTwo X := by
    refine ⟨U, T.increasing, eq_univ_of_forall fun x => mem_iUnion.mpr (T.covers x), fun n =>
      ⟨?_, ⟨?_⟩⟩⟩
    · intro h
      apply T.proper h0 n
      change T.j (n + 1) 0 ∈ U n
      rw [h]
      trivial
    · exact {
        toFun := fun x => q n x.val
        invFun := fun v => ⟨(q n).symm v, (q n).map_target (show v ∈ (q n).target from trivial)⟩
        left_inv := fun x => Subtype.ext ((q n).left_inv x.property)
        right_inv := fun v => (q n).right_inv (show v ∈ (q n).target from trivial)
        contMDiff_toFun := (contMDiffOn_of_mem_maximalAtlas (hq n)).comp_contMDiff
          contMDiff_subtype_val (fun x => x.property)
        contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff (U n) _).mp (hs n) }
  intro hall
  obtain ⟨e⟩ := hall X hlong
  refine T.obstruction h0 hp ho (fun n => ?_) e
  have hcomp := (hs n).comp (contMDiff_iff_contDiff.mpr model.contDiff)
  have he : (q n).symm ∘ model = T.j n := by
    ext x : 1
    change T.j n (model.symm (model x)) = _
    rw [model.symm_apply_apply]
  rw [he] at hcomp
  exact hcomp

end Tower

end

/--
Resolved false: Wold constructs a long ℂ² (an increasing union of proper subdomains biholomorphic to
ℂ²) which is not Stein, hence not biholomorphic to ℂ². Source: G. Buzzard, J. E. Fornæss, E. A.
Gavosto, S. G. Krantz (eds.), The Several Complex Variables Problem List, arXiv:math/9509202 (1995),
Problem 4.3.3; resolution: E. F. Wold, A long ℂ² which is not Stein, Ark. Mat. 48 (2010), 207-210,
Theorem 1.1 (a complex manifold X = ⋃ Xᵢ with Xᵢ ⊂ Xᵢ₊₁ and Xᵢ biholomorphic to ℂ², and X not
Stein), answering negatively the question 'Is any long ℂ² biholomorphic to ℂ²?' posed in §1,
https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/7969-11512_2008_Article_84.pdf.
-/
public theorem everyLongCTwoBiholomorphic_refuted : ¬ everyLongCTwoBiholomorphic
    := by
  obtain ⟨f, hf, h0, hp⟩ := embedding
  obtain ⟨X, ⟨T⟩⟩ := tower_exists hf
  exact T.refute hf h0 hp

end MathlibExt.Analysis.LongCTwoNotBiholomorphicAMR119Problem0014Wanted
