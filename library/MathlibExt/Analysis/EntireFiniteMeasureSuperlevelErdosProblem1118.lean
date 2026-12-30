/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units
import MathlibExt.Analysis.Runge

/-!
# Finite-measure superlevel sets of entire functions (Erdős Problem 1118)

Erdős Problem 1118 asks, for a non-constant entire function `f` such that
`E(c) = {z : |f(z)| > c}` has finite measure for some `c`, what the minimum growth rate of `f`
is, and whether `E(c')` must then have finite measure for some `c' < c`. Gol'dberg answered the
second question negatively in 1979: for every `m > 0` there is a non-constant entire `f` whose set
`{c > 0 : E(c) has finite measure}` is exactly `[m, ∞)`.

`finiteMeasureSuperlevelLowerable_refuted` proves that negative answer. The construction here uses
Runge approximation to build a non-constant entire `f` with `E(1)` of finite measure and `E(c')` of
infinite measure for every `c' < 1`, a counterexample with threshold `c = 1`.

Only the second question is formalized; the growth question (answered by Hayman's integral
condition `∫ r / log log M(r) dr < ∞`, proved by Camera and by Gol'dberg) is not. Measure is
Lebesgue measure on `ℂ`.

Source: T. F. Bloom, Erdős Problems, Problem #1118, https://www.erdosproblems.com/1118 (status
SOLVED); resolution: A. A. Gol'dberg, Sets on which the modulus of an entire function has a lower
bound, Sibirsk. Mat. Zh. (1979), 512-518. UnsolvedMath record UM-30007167 (`EP-1118`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Analysis.EntireFiniteMeasureSuperlevelErdosProblem1118Wanted

section Helpers

noncomputable section

open Filter MeasureTheory Metric Polynomial Set
open scoped ENNReal Polynomial Topology

-- The closure of the polynomial algebra has the same coordinate spectrum as
-- the ambient algebra when the complement of the compact set is connected.
private lemma approximatePolynomial {K : Set ℂ} (hK : IsCompact K)
    (hc : IsPreconnected Kᶜ)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z ∈ K, ‖f z - p.eval z‖ < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let Z : C(K, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let P := (aeval (R := ℂ) Z).range
  let S := P.topologicalClosure
  have : IsClosed (S : Set C(K, ℂ)) := P.isClosed_topologicalClosure
  let : CompleteSpace S := (P.isClosed_topologicalClosure).completeSpace_coe
  let W : S := ⟨Z, P.le_topologicalClosure ⟨X, aeval_X Z⟩⟩
  have hspec : spectrum ℂ Z = K := by
    ext a
    rw [← not_iff_not, spectrum.notMem_iff, ContinuousMap.isUnit_iff_forall_ne_zero]
    change (∀ z : K, a - (z : ℂ) ≠ 0) ↔ a ∉ K
    refine ⟨fun h ha => h ⟨a, ha⟩ (sub_self a), ?_⟩
    intro ha z hz
    exact ha ((sub_eq_zero.mp hz).symm ▸ z.2)
  have hW : spectrum ℂ W = K := by
    have hpre : IsPreconnected (spectrum ℂ (W : C(K, ℂ)))ᶜ := by
      change IsPreconnected (spectrum ℂ Z)ᶜ
      rwa [hspec]
    exact (Subalgebra.spectrum_eq_of_isPreconnected_compl S W hpre).trans hspec
  obtain ⟨p, q, hq, hrat⟩ :=
    MathlibExt.Analysis.RungeWanted.ComplexAnalysis.runge K hK {x | AnalyticAt ℂ f x}
      (isOpen_analyticAt ℂ f) (fun z hz => hf z hz) f (fun _ hz => hz)
      (ε / 2) (half_pos hε)
  have hu : IsUnit (aeval W q) := by
    apply spectrum.isUnit_of_zero_notMem (R := ℂ)
    rw [spectrum.map_polynomial_aeval, hW]
    rintro ⟨a, ha, hva⟩
    exact hq a ha hva
  let g : S := aeval W p * ↑hu.unit⁻¹
  have heval (r : ℂ[X]) (z : K) : (aeval W r : C(K, ℂ)) z = r.eval (z : ℂ) := by
    let e := (ContinuousMap.evalAlgHom ℂ ℂ z).comp S.val
    change e (aeval W r) = r.eval (z : ℂ)
    rw [← aeval_algHom_apply]
    exact congrFun (coe_aeval_eq_eval _) r
  have hg (z : K) : (g : C(K, ℂ)) z = p.eval (z : ℂ) / q.eval (z : ℂ) := by
    have he := congrArg (fun s : S => (s : C(K, ℂ)) z) (IsUnit.mul_val_inv hu)
    change (aeval W q : C(K, ℂ)) z * (↑(↑hu.unit⁻¹ : S) : C(K, ℂ)) z = 1 at he
    rw [heval] at he
    change (aeval W p : C(K, ℂ)) z * (↑(↑hu.unit⁻¹ : S) : C(K, ℂ)) z = _
    rw [heval, div_eq_mul_inv, ← inv_mul_cancel_left₀ (hq z z.2)
      ((↑(↑hu.unit⁻¹ : S) : C(K, ℂ)) z), he, mul_one]
  obtain ⟨G, ⟨r, rfl⟩, hdist⟩ :=
    Metric.mem_closure_iff.mp (show (g : C(K, ℂ)) ∈ closure (P : Set C(K, ℂ)) from g.2)
      (ε / 2) (half_pos hε)
  refine ⟨r, fun z hz => ?_⟩
  have hr : (aeval Z r) ⟨z, hz⟩ = r.eval z := by
    change ContinuousMap.evalAlgHom ℂ ℂ ⟨z, hz⟩ (aeval Z r) = r.eval z
    rw [← aeval_algHom_apply]
    exact congrFun (coe_aeval_eq_eval _) r
  have h := (ContinuousMap.dist_apply_le_dist (f := (g : C(K, ℂ))) (g := aeval Z r)
    ⟨z, hz⟩).trans_lt hdist
  rw [hg, hr, dist_eq_norm] at h
  have htriangle := dist_triangle (f z) (p.eval z / q.eval z) (r.eval z)
  simp only [dist_eq_norm] at htriangle
  linarith [hrat z hz]

private def coordinates : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph

private def rectangle (s t : Set ℝ) : Set ℂ := coordinates ⁻¹' (s ×ˢ t)

private def square (r : ℝ) : Set ℂ := rectangle (Icc (-r) r) (Icc (-r) r)

private lemma mem_square {r : ℝ} {z : ℂ} :
    z ∈ square r ↔ |z.re| ≤ r ∧ |z.im| ≤ r := by
  change (z.re ∈ Icc (-r) r ∧ z.im ∈ Icc (-r) r) ↔ _
  simp only [mem_Icc, abs_le]

private lemma square_mono {r s : ℝ} (h : r ≤ s) : square r ⊆ square s :=
  fun _ hz => mem_square.mpr ⟨((mem_square.mp hz).1).trans h, ((mem_square.mp hz).2).trans h⟩

private lemma isCompact_rectangle {s t : Set ℝ} (hs : IsCompact s) (ht : IsCompact t) :
    IsCompact (rectangle s t) :=
  coordinates.isCompact_preimage.mpr (hs.prod ht)

private lemma isCompact_square (r : ℝ) : IsCompact (square r) :=
  isCompact_rectangle isCompact_Icc isCompact_Icc

private lemma grid_compl_preconnected {s : Set ℝ} :
    IsPreconnected (rectangle s s)ᶜ := by
  rcases em (∃ a, a ∉ s) with ⟨a, ha⟩ | hs
  swap
  · have huniv : rectangle s s = univ :=
      eq_univ_of_forall fun _ => ⟨not_not.mp fun h => hs ⟨_, h⟩, not_not.mp fun h => hs ⟨_, h⟩⟩
    rw [huniv, compl_univ]
    exact isPreconnected_empty
  let V (x : ℝ) : Set (ℝ × ℝ) := {x} ×ˢ univ
  let H (y : ℝ) : Set (ℝ × ℝ) := univ ×ˢ {y}
  have hV x : IsPreconnected (V x) := isPreconnected_singleton.prod isPreconnected_univ
  have hH y : IsPreconnected (H y) := isPreconnected_univ.prod isPreconnected_singleton
  have vsub {x : ℝ} (hx : x ∉ s) : V x ⊆ (s ×ˢ s)ᶜ := by
    rintro ⟨u, v⟩ hu
    have he : u = x := hu.1
    exact fun h => hx (he ▸ h.1)
  have hsub {y : ℝ} (hy : y ∉ s) : H y ⊆ (s ×ˢ s)ᶜ := by
    rintro ⟨u, v⟩ hv
    have he : v = y := hv.2
    exact fun h => hy (he ▸ h.2)
  have hp : IsPreconnected (s ×ˢ s)ᶜ := by
    apply isPreconnected_of_forall (a, a)
    rintro ⟨x, y⟩ hxy
    change ¬ (x ∈ s ∧ y ∈ s) at hxy
    rcases not_and_or.mp hxy with hx | hy
    · exact ⟨V x ∪ H a, union_subset (vsub hx) (hsub ha), Or.inr ⟨trivial, rfl⟩,
        Or.inl ⟨rfl, trivial⟩, (hV x).union (x, a) ⟨rfl, trivial⟩ ⟨trivial, rfl⟩ (hH a)⟩
    · exact ⟨V a ∪ H y, union_subset (vsub ha) (hsub hy), Or.inl ⟨rfl, trivial⟩,
        Or.inr ⟨trivial, rfl⟩, (hV a).union (a, y) ⟨rfl, trivial⟩ ⟨trivial, rfl⟩ (hH y)⟩
  rw [rectangle, ← preimage_compl]
  exact coordinates.isPreconnected_preimage.mpr hp

private def radius (n : ℕ) : ℝ := n + 1

private noncomputable def tolerance (n : ℕ) : ℝ := (1 / 4) ^ n / 8

private lemma tolerance_pos (n : ℕ) : 0 < tolerance n := by
  unfold tolerance
  positivity

private lemma tolerance_succ (n : ℕ) : tolerance (n + 1) = tolerance n / 4 := by
  simp [tolerance, pow_succ]
  ring

private lemma tolerance_le (n : ℕ) : tolerance n ≤ 1 / 8 := by
  unfold tolerance
  have h : (1 / 4 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma tolerance_limit : Tendsto tolerance atTop (𝓝 0) := by
  unfold tolerance
  simpa only [zero_div] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).div_const 8

private noncomputable def gap (n : ℕ) : ℝ := tolerance n / (8 * radius (n + 1))

private def intervals (n : ℕ) : Set ℝ :=
  Icc (-radius (n + 1)) (-(radius n + gap n)) ∪ Icc (-radius n) (radius n) ∪
    Icc (radius n + gap n) (radius (n + 1))

private def grid (n : ℕ) : Set ℂ := rectangle (intervals n) (intervals n)

private def tiles (n : ℕ) : Set ℂ := grid n \ square (radius n)

private def gaps (n : ℕ) : Set ℂ := square (radius (n + 1)) \ grid n

private lemma radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

private lemma radius_mono : Monotone radius := by
  intro n m h
  exact add_le_add_left (by exact_mod_cast h) 1

private lemma gap_pos (n : ℕ) : 0 < gap n :=
  div_pos (tolerance_pos n) (mul_pos (by norm_num) (radius_pos _))

private lemma interval_bounds {n : ℕ} {x : ℝ} (hx : x ∈ intervals n) :
    x ∈ Icc (-radius (n + 1)) (radius (n + 1)) := by
  have h := radius_mono (Nat.le_succ n)
  have hp := radius_pos n
  have hg := gap_pos n
  rcases hx with (hx | hx) | hx <;> exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma square_subset_grid (n : ℕ) : square (radius n) ⊆ grid n :=
  fun _ hz => ⟨Or.inl (Or.inr hz.1), Or.inl (Or.inr hz.2)⟩

private lemma grid_subset_square (n : ℕ) : grid n ⊆ square (radius (n + 1)) :=
  fun _ hz => ⟨interval_bounds hz.1, interval_bounds hz.2⟩

private lemma exists_approximation (n : ℕ) (p : ℂ[X]) :
    ∃ q : ℂ[X], (∀ z ∈ square (radius n), dist (q.eval z) (p.eval z) < tolerance n) ∧
      ∀ z ∈ tiles n, dist (q.eval z) ((1 - 2 * tolerance n : ℝ) : ℂ) < tolerance n := by
  classical
  let r := radius n + gap n / 2
  let D := rectangle (Ioo (-r) r) (Ioo (-r) r)
  let E := (square r)ᶜ
  have hD : IsOpen D := (isOpen_Ioo.prod isOpen_Ioo).preimage coordinates.continuous
  have hE : IsOpen E := (isCompact_square r).isClosed.isOpen_compl
  have hpD : square (radius n) ⊆ D := by
    intro z hz
    have hg := gap_pos n
    have h {x : ℝ} (hx : x ∈ Icc (-radius n) (radius n)) : x ∈ Ioo (-r) r := by
      change - (radius n + gap n / 2) < x ∧ x < radius n + gap n / 2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨h hz.1, h hz.2⟩
  have hDE : D ⊆ square r := fun _ hz =>
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, ⟨hz.2.1.le, hz.2.2.le⟩⟩
  have hsplit {x : ℝ} (hx : x ∈ intervals n) (hr : x ∈ Icc (-r) r) :
      x ∈ Icc (-radius n) (radius n) := by
    have hg := gap_pos n
    rcases hx with (hx | hx) | hx
    · exfalso
      dsimp [r] at hr
      linarith [hr.1, hx.2]
    · exact hx
    · exfalso
      dsimp [r] at hr
      linarith [hr.2, hx.1]
  have htE : tiles n ⊆ E := fun _ hz hr => hz.2 ⟨hsplit hz.1.1 hr.1, hsplit hz.1.2 hr.2⟩
  let v : ℂ := ((1 - 2 * tolerance n : ℝ) : ℂ)
  let f (z : ℂ) := if z ∈ D then p.eval z else v
  have hf : AnalyticOnNhd ℂ f (D ∪ E) := by
    intro z hz
    rcases hz with hz | hz
    · refine (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) p z trivial).congr ?_
      filter_upwards [hD.mem_nhds hz] with w hw
      simp [f, hw]
    · refine (analyticAt_const (v := v)).congr ?_
      filter_upwards [hE.mem_nhds hz] with w hw
      exact (ite_eq_right (show w ∉ D from fun hd => hw (hDE hd))).symm
  have hK : IsCompact (grid n) := by
    have h : IsCompact (intervals n) := (isCompact_Icc.union isCompact_Icc).union isCompact_Icc
    exact isCompact_rectangle h h
  have hpre := grid_compl_preconnected (s := intervals n)
  have hKU : grid n ⊆ D ∪ E := by
    intro z hz
    by_cases h : z ∈ square (radius n)
    · exact Or.inl (hpD h)
    · exact Or.inr (htE ⟨hz, h⟩)
  obtain ⟨q, hq⟩ := approximatePolynomial hK hpre (hf.mono hKU) (tolerance_pos n)
  refine ⟨q, fun z hz => ?_, fun z hz => ?_⟩
  · simpa [f, hpD hz, dist_eq_norm, norm_sub_rev] using hq z (square_subset_grid n hz)
  · have h : z ∉ D := fun hd => htE hz (hDE hd)
    simpa [f, h, v, dist_eq_norm, norm_sub_rev] using hq z hz.1

-- Each new polynomial changes the previous one by at most the geometric tolerance
-- on the previous square. The bound survives passage to the locally uniform limit.
private lemma exists_entire_limit :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ dist (f 0) 2 ≤ 1 / 4 ∧
      ∀ n z, z ∈ tiles n → dist (f z) ((1 - 2 * tolerance n : ℝ) : ℂ) ≤
        3 * tolerance n / 2 := by
  classical
  choose Q hQ using exists_approximation
  let p : ℕ → ℂ[X] := Nat.rec (C 2) Q
  have hstep (n : ℕ) (z : ℂ) (hz : z ∈ square (radius n)) :
      dist ((p (n + 1)).eval z) ((p n).eval z) < tolerance n :=
    (hQ n (p n)).1 z hz
  have hbound {n m : ℕ} (hnm : n ≤ m) {z : ℂ} (hz : z ∈ square (radius n)) :
      dist ((p m).eval z) ((p n).eval z) ≤ 2 * (tolerance n - tolerance m) := by
    induction m, hnm using Nat.le_induction with
    | base => simp
    | succ m hnm ih =>
      have hs := hstep m z (square_mono (radius_mono hnm) hz)
      have ht := tolerance_pos m
      rw [tolerance_succ]
      linarith [dist_triangle ((p (m + 1)).eval z) ((p m).eval z) ((p n).eval z)]
  have hbound' {n m : ℕ} (hnm : n ≤ m) {z : ℂ} (hz : z ∈ square (radius n)) :
      dist ((p m).eval z) ((p n).eval z) ≤ 2 * tolerance n :=
    (hbound hnm hz).trans (by linarith [tolerance_pos m])
  have hlarge (r ε : ℝ) (hε : 0 < ε) :
      ∃ n : ℕ, r < radius n ∧ tolerance n < ε := by
    have hr : ∀ᶠ n in atTop, r < radius n :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop r |>.mono fun n hn =>
        lt_trans hn (lt_add_one (n : ℝ))
    exact (hr.and (tolerance_limit.eventually_lt_const hε)).exists
  have hball {n : ℕ} {z : ℂ} (hz : ‖z‖ ≤ radius n) : z ∈ square (radius n) := by
    exact mem_square.mpr ⟨(Complex.abs_re_le_norm z).trans hz, (Complex.abs_im_le_norm z).trans hz⟩
  have hc (z : ℂ) : CauchySeq (fun n => (p n).eval z) := by
    refine Metric.cauchySeq_iff'.mpr fun ε hε => ?_
    obtain ⟨n, hn, he⟩ := hlarge ‖z‖ (ε / 2) (half_pos hε)
    exact ⟨n, fun m hm => (hbound' hm (hball hn.le)).trans_lt (by linarith)⟩
  choose f hf using fun z => cauchySeq_tendsto_of_complete (hc z)
  have hlim (n : ℕ) (z : ℂ) (hz : z ∈ square (radius n)) :
      dist (f z) ((p n).eval z) ≤ 2 * tolerance n :=
    isClosed_closedBall.mem_of_tendsto (hf z) <|
      (eventually_ge_atTop n).mono fun _ hm => hbound' hm hz
  have hloc : TendstoLocallyUniformly (fun n => (p n).eval) f atTop := by
    refine Metric.tendstoLocallyUniformly_iff.mpr fun ε hε x => ?_
    obtain ⟨n, hn, he⟩ := hlarge ‖x‖ (ε / 4) (by positivity)
    refine ⟨ball (0 : ℂ) (radius n), isOpen_ball.mem_nhds (by simpa using hn), ?_⟩
    filter_upwards [eventually_ge_atTop n] with m hm z hz
    have hz' := hball (le_of_lt (mem_ball_zero_iff.mp hz))
    linarith [hlim n z hz', hbound' hm hz',
      dist_triangle_right (f z) ((p m).eval z) ((p n).eval z)]
  refine ⟨f, differentiableOn_univ.mp (hloc.tendstoLocallyUniformlyOn.differentiableOn
    (.of_forall fun n => (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (p n)).differentiableOn)
    isOpen_univ), ?_, fun n z hz => ?_⟩
  · have h := hlim 0 0 (mem_square.mpr (by norm_num [radius]))
    norm_num [p, tolerance] at h
    exact h
  · have h₁ := hlim (n + 1) z (grid_subset_square n hz.1)
    have h₂ := (hQ n (p n)).2 z hz
    change dist ((p (n + 1)).eval z) _ < _ at h₂
    rw [tolerance_succ] at h₁
    linarith [dist_triangle (f z) ((p (n + 1)).eval z) ((1 - 2 * tolerance n : ℝ) : ℂ)]

private lemma volume_rectangle {s t : Set ℝ} :
    volume (rectangle s t) = volume s * volume t := by
  rw [show rectangle s t = Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) from rfl,
    Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod]

private def gapIntervals (n : ℕ) : Set ℝ :=
  Ioo (-(radius n + gap n)) (-radius n) ∪ Ioo (radius n) (radius n + gap n)

private lemma mem_gapIntervals {n : ℕ} {x : ℝ}
    (hx : x ∈ Icc (-radius (n + 1)) (radius (n + 1))) (hn : x ∉ intervals n) :
    x ∈ gapIntervals n := by
  have hl : ¬ x ≤ -(radius n + gap n) := fun h => hn (Or.inl (Or.inl ⟨hx.1, h⟩))
  have hr : ¬ radius n + gap n ≤ x := fun h => hn (Or.inr ⟨h, hx.2⟩)
  by_cases h : x < -radius n
  · exact Or.inl ⟨lt_of_not_ge hl, h⟩
  · have h' : ¬ x ≤ radius n := fun hu => hn (Or.inl (Or.inr ⟨le_of_not_gt h, hu⟩))
    exact Or.inr ⟨lt_of_not_ge h', lt_of_not_ge hr⟩

private lemma volume_gaps_le (n : ℕ) : volume (gaps n) ≤ ENNReal.ofReal (tolerance n) := by
  let R := radius (n + 1)
  let I := Icc (-R) R
  let J := gapIntervals n
  have hJ : MeasurableSet J := measurableSet_Ioo.union measurableSet_Ioo
  have hvolI : volume I = ENNReal.ofReal (2 * R) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  have hvolJ : volume J ≤ ENNReal.ofReal (2 * gap n) := by
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Ioo, Real.volume_Ioo]
    have hx : -radius n - -(radius n + gap n) = gap n := by ring
    have hy : radius n + gap n - radius n = gap n := by ring
    rw [hx, hy, ← ENNReal.ofReal_add (gap_pos n).le (gap_pos n).le, two_mul]
  have hcover : gaps n ⊆ rectangle J I ∪ rectangle I J := by
    intro z hz
    have hn : ¬ (z.re ∈ intervals n ∧ z.im ∈ intervals n) := hz.2
    rcases not_and_or.mp hn with h | h
    · exact Or.inl ⟨mem_gapIntervals hz.1.1 h, hz.1.2⟩
    · exact Or.inr ⟨hz.1.1, mem_gapIntervals hz.1.2 h⟩
  calc
    _ ≤ volume (rectangle J I) + volume (rectangle I J) :=
      (measure_mono hcover).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (2 * gap n) * ENNReal.ofReal (2 * R) +
        ENNReal.ofReal (2 * R) * ENNReal.ofReal (2 * gap n) := by
      rw [volume_rectangle (s := J) (t := I), volume_rectangle (s := I) (t := J), hvolI]
      gcongr
    _ = _ := by
      have hgap : 0 ≤ 2 * gap n := by linarith [gap_pos n]
      have hR' : 0 ≤ 2 * R := by
        have := radius_pos (n + 1)
        dsimp [R]
        linarith
      have hprod := mul_nonneg hgap hR'
      rw [mul_comm (ENNReal.ofReal (2 * R)), ← ENNReal.ofReal_mul hgap,
        ← ENNReal.ofReal_add hprod hprod]
      congr 1
      have hR := (radius_pos (n + 1)).ne'
      dsimp [R, gap]
      field_simp
      ring

private lemma volume_all_gaps_lt_top : volume (⋃ n, gaps n) < ⊤ := by
  refine (measure_iUnion_le gaps).trans_lt ?_
  refine (tsum_le_tsum volume_gaps_le).trans_lt ?_
  have hs : Summable tolerance := by
    unfold tolerance
    exact (summable_geometric_of_norm_lt_one (x := (1 / 4 : ℝ)) (by norm_num)).div_const 8
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (tolerance_pos n).le) hs]
  exact ENNReal.ofReal_lt_top

private lemma volume_union_lt_top {s t : Set ℂ} (hs : volume s < ⊤) (ht : volume t < ⊤) :
    volume (s ∪ t) < ⊤ :=
  (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hs, ht⟩)

private lemma square_and_gaps_cover (N : ℕ) {S : Set ℂ}
    (ht : ∀ n ≥ N, tiles n ⊆ S) :
    univ ⊆ (square (radius N) ∪ ⋃ n, gaps n) ∪ S := by
  have hs {m : ℕ} (hm : N ≤ m) : square (radius m) ⊆
      (square (radius N) ∪ ⋃ n, gaps n) ∪ S := by
    induction m, hm using Nat.le_induction with
    | base => exact subset_union_left.trans subset_union_left
    | succ m hnm ih =>
      intro z hz
      by_cases h : z ∈ square (radius m)
      · exact ih h
      by_cases h' : z ∈ grid m
      · exact Or.inr (ht m hnm ⟨h', h⟩)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨m, hz, h'⟩))
  intro z _
  obtain ⟨n, hn⟩ := exists_nat_gt (max |z.re| |z.im|)
  have hnr : (n : ℝ) ≤ radius (max N n) :=
    (le_of_lt (lt_add_one _)).trans (radius_mono (le_max_right N n))
  exact hs (le_max_left N n) (mem_square.mpr
    ⟨(le_max_left _ _).trans (hn.le.trans hnr), (le_max_right _ _).trans (hn.le.trans hnr)⟩)

private lemma complex_volume_univ : volume (univ : Set ℂ) = ⊤ := by
  have h : rectangle univ univ = univ := by simp [rectangle]
  rw [← h, volume_rectangle]
  simp

private lemma counterexample :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ (∃ z w, f z ≠ f w) ∧
      volume {z : ℂ | (1 : ℝ) < ‖f z‖} < ⊤ ∧
      ∀ c < (1 : ℝ), volume {z : ℂ | c < ‖f z‖} = ⊤ := by
  obtain ⟨f, hf, hzero, htiles⟩ := exists_entire_limit
  have hnorm (n : ℕ) (z : ℂ) (hz : z ∈ tiles n) :
      1 - 7 * tolerance n / 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ 1 := by
    let v : ℂ := ((1 - 2 * tolerance n : ℝ) : ℂ)
    have hv : ‖v‖ = 1 - 2 * tolerance n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
      linarith [tolerance_le n]
    have hd : dist (f z) v ≤ _ := htiles n z hz
    have hu := norm_sub_norm_le (f z) v
    have hl := norm_sub_norm_le v (f z)
    rw [← dist_eq_norm] at hu hl
    rw [hv, dist_comm v] at hl
    rw [hv] at hu
    constructor <;> linarith [tolerance_pos n]
  have hsmall (N : ℕ) : volume (square (radius N) ∪ ⋃ n, gaps n) < ⊤ :=
    volume_union_lt_top (isCompact_square _).measure_lt_top volume_all_gaps_lt_top
  have hfin : volume {z : ℂ | (1 : ℝ) < ‖f z‖} < ⊤ := by
    refine (measure_mono (t := square (radius 0) ∪ ⋃ n, gaps n) ?_).trans_lt (hsmall 0)
    intro z hz
    have h := square_and_gaps_cover 0 (S := {z : ℂ | ‖f z‖ ≤ 1})
      (fun n _ z hz' => (hnorm n z hz').2) (mem_univ z)
    exact h.resolve_right (fun hh => (not_le_of_gt (show (1 : ℝ) < ‖f z‖ from hz)) hh)
  refine ⟨f, hf, ?_, hfin, fun c hc => ?_⟩
  · by_contra! h
    have h₁ : (1 : ℝ) < ‖f 0‖ := by
      have hd := norm_sub_norm_le (2 : ℂ) (f 0)
      rw [← dist_eq_norm, dist_comm (2 : ℂ)] at hd
      norm_num at hd
      linarith
    have hh : {z : ℂ | (1 : ℝ) < ‖f z‖} = univ := by
      ext z
      simp [h z 0, h₁]
    rw [hh, complex_volume_univ] at hfin
    exact (lt_irrefl _ hfin)
  · by_contra h
    have hct : volume {z : ℂ | c < ‖f z‖} < ⊤ := lt_top_iff_ne_top.mpr h
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (tolerance_limit.eventually_lt_const (show 0 < (1 - c) / 4 by linarith))
    have he : ∀ n ≥ N, tiles n ⊆ {z : ℂ | c < ‖f z‖} := by
      intro n hn z hz
      have hb := (hnorm n z hz).1
      have ht := hN n hn
      exact show c < ‖f z‖ from by linarith
    have htotal := (measure_mono (square_and_gaps_cover N he)).trans_lt
      (volume_union_lt_top (hsmall N) hct)
    rw [complex_volume_univ] at htotal
    exact (lt_irrefl _ htotal)

end

end Helpers

/-- Erdős Problem 1118, second question: if `f` is a non-constant entire function and
`E(c) = {z : |f(z)| > c}` has finite measure, then `E(c')` has finite measure for some `c' < c`. -/
def finiteMeasureSuperlevelLowerable : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → (∃ z w, f z ≠ f w) → ∀ c : ℝ,
    MeasureTheory.volume {z : ℂ | c < ‖f z‖} < ⊤ →
      ∃ c' < c, MeasureTheory.volume {z : ℂ | c' < ‖f z‖} < ⊤

/--
Resolved false: Gol'dberg proved that for every `m > 0` some non-constant entire `f` has
`{c > 0 : E(c) has finite measure} = [m, ∞)`, so `E(m)` has finite measure while `E(c')` has
infinite measure for every `c' < m`: such an `f` is a counterexample with `c = m`. Non-constancy
is what matters, since the constant `f = m` has the same set `[m, ∞)`. erdosproblems.com/1118
records the negative answer. Source: T. F. Bloom, Erdős Problems,
Problem #1118, https://www.erdosproblems.com/1118 (status SOLVED); resolution: A. A. Gol'dberg, Sets
on which the modulus of an entire function has a lower bound, Sibirsk. Mat. Zh. (1979), 512-518, for
any m > 0 there are non-constant entire f whose set T = {c > 0 : |E(c)| < ∞} is [m, ∞)
(erdosproblems.com/1118), https://www.erdosproblems.com/1118.
-/
public theorem finiteMeasureSuperlevelLowerable_refuted : ¬ finiteMeasureSuperlevelLowerable
    := by
  intro h
  obtain ⟨f, hf, hn, hfin, hinf⟩ := counterexample
  obtain ⟨c, hc, ht⟩ := h f hf hn 1 hfin
  exact ht.ne (hinf c hc)

end MathlibExt.Analysis.EntireFiniteMeasureSuperlevelErdosProblem1118Wanted
