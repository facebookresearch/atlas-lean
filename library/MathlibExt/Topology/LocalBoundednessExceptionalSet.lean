/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Where can a pointwise bounded family fail to have a common local bound?

Closed norm sublevel sets give a category obstruction on a Baire space. On the real line the
obstruction is sharp: continuous peaks in shrinking bands outside a closed nowhere dense set
realize it without any point belonging to infinitely many peaks.
-/

public section

open Filter Set Metric
open scoped Topology

namespace MathlibExt.LocalBoundedness

/-- **A pointwise bounded continuous family has a common local bound on a dense open set.**
On a Baire space $X$, let $(f_i)$ be any family of continuous maps to a seminormed additive
group. Suppose the norms $\|f_i(x)\|$ are bounded over $i$ for every $x$. The set of points
having a neighborhood on which one real bound works for every $f_i$ is open and dense.

Source: proved here using the Baire category theorem. For related questions on pointwise limits
and moving peaks, see Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.10, p. 233,
https://www.jirka.org/ra/. The common local bound is a separate conclusion. -/
theorem open_dense_common_local_bound {X E ι : Type*} [TopologicalSpace X] [BaireSpace X]
    [SeminormedAddGroup E] {f : ι → X → E} (hf : ∀ i, Continuous (f i))
    (hb : ∀ x, ∃ M : ℝ, ∀ i, ‖f i x‖ ≤ M) :
    let U := {x | ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, ‖f i y‖ ≤ M}
    IsOpen U ∧ Dense U := by
  let A (k : ℕ) : Set X := ⋂ i, {y | ‖f i y‖ ≤ (k : ℝ)}
  have hc (k : ℕ) : IsClosed (A k) := isClosed_iInter fun i ↦
    isClosed_le (hf i).norm continuous_const
  have hcover : ⋃ k, A k = univ := eq_univ_of_forall fun x ↦ by
    obtain ⟨M, hx⟩ := hb x
    obtain ⟨k, hk⟩ := exists_nat_ge M
    exact mem_iUnion.mpr ⟨k, mem_iInter.mpr fun i ↦ (hx i).trans hk⟩
  have eqn : {x | ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, ‖f i y‖ ≤ M} = ⋃ k, interior (A k) := by
    ext x
    constructor
    · rintro ⟨M, hM⟩
      obtain ⟨k, hk⟩ := exists_nat_ge M
      exact mem_iUnion.mpr ⟨k, mem_interior_iff_mem_nhds.mpr
        (hM.mono fun y hy ↦ mem_iInter.mpr fun i ↦ (hy i).trans hk)⟩
    · intro hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      have hA : ∀ᶠ y in 𝓝 x, y ∈ A k := mem_interior_iff_mem_nhds.mp hk
      exact ⟨k, hA.mono fun y hy i ↦ mem_iInter.mp hy i⟩
  change IsOpen _ ∧ Dense _
  rw [eqn]
  exact ⟨isOpen_iUnion fun _ ↦ isOpen_interior, dense_iUnion_interior_of_closed hc hcover⟩

/-- **Closed nowhere dense sets are exactly the possible failures of common local boundedness.**
A subset of the real line is closed and nowhere dense if and only if it is the set of points
where no neighborhood bounds all terms of some sequence of nonnegative continuous real
functions. The sequence in this equivalence is required to be eventually zero at each point.

Source: proved here. Jiří Lebl, *Basic Analysis I*, v6.3, §6.1, Exercise 6.1.10, p. 233,
https://www.jirka.org/ra/, asks about moving unit peaks on $[0,1]$ and convergence to zero.
The characterization of prescribed exceptional sets on the real line is derived here. -/
theorem closed_nowhereDense_iff_local_bound_failure (s : Set ℝ) :
    (IsClosed s ∧ IsNowhereDense s) ↔ ∃ f : ℕ → ℝ → ℝ,
      (∀ n, Continuous (f n)) ∧ (∀ n x, 0 ≤ f n x) ∧ (∀ x, ∀ᶠ n in atTop, f n x = 0) ∧
      s = {x | ¬∃ M : ℝ, ∀ᶠ y in 𝓝 x, ∀ n, ‖f n y‖ ≤ M} := by
  constructor
  · rintro ⟨hc, hn⟩
    rcases s.eq_empty_or_nonempty with rfl | hne
    · refine ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, by simp, by simp, ?_⟩
      ext x
      constructor
      · exact False.elim
      · intro h; exact h ⟨0, .of_forall fun _ _ ↦ by simp⟩
    let d (x : ℝ) := infDist x s
    let a (n : ℕ) := (n : ℝ) + 1
    let f (n : ℕ) (x : ℝ) := a n * max 0 (1 - |a n * d x - 1|)
    have hd : Continuous d := continuous_infDist_pt s
    have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
    have nonneg (n : ℕ) (x : ℝ) : 0 ≤ f n x := mul_nonneg (ha n).le (le_max_left _ _)
    have cap (n : ℕ) (x : ℝ) : f n x ≤ a n := by
      have H : max 0 (1 - |a n * d x - 1|) ≤ 1 := max_le zero_le_one (sub_le_self _ (abs_nonneg _))
      simpa only [mul_one] using mul_le_mul_of_nonneg_left H (ha n).le
    have far {n x} (h : 2 ≤ a n * d x) : f n x = 0 := by
      have H : 1 ≤ |a n * d x - 1| := by linarith [le_abs_self (a n * d x - 1)]
      simp [f, max_eq_left (sub_nonpos.mpr H)]
    have onSet {x} (hx : x ∈ s) (n) : f n x = 0 := by simp [f, d, infDist_zero_of_mem hx]
    refine ⟨f, fun n ↦ ?_, nonneg, fun x ↦ ?_, ?_⟩
    · exact continuous_const.mul (continuous_const.max
        (continuous_const.sub (((continuous_const.mul hd).sub continuous_const).abs)))
    · by_cases hx : x ∈ s
      · exact .of_forall (onSet hx)
      have hdx : 0 < d x := (hc.notMem_iff_infDist_pos hne).mp hx
      obtain ⟨N, hN⟩ := exists_nat_ge (2 / d x)
      filter_upwards [eventually_ge_atTop N] with n hn
      apply far
      have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
      exact (div_le_iff₀ hdx).mp (hN.trans (by dsimp [a]; linarith))
    · ext x
      constructor
      · intro hx
        rintro ⟨M, hM⟩
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hM
        have hcompl := (isClosed_isNowhereDense_iff_compl.mp ⟨hc, hn⟩).2
        obtain ⟨y, hy, hys⟩ := hcompl.inter_open_nonempty _ isOpen_ball
          (show (ball x ε).Nonempty from ⟨x, mem_ball_self hε⟩)
        have hdy : 0 < d y := (hc.notMem_iff_infDist_pos hne).mp hys
        obtain ⟨n, hn'⟩ := exists_nat_gt (max M (1 / d y))
        have hM' : M < a n := by dsimp [a]; linarith [(le_max_left M (1 / d y)).trans_lt hn']
        have hrec : 1 / a n ≤ d y := by
          apply (div_le_iff₀ (ha n)).mpr
          have H : 1 / d y ≤ a n := by dsimp [a]; linarith [(le_max_right M (1 / d y)).trans_lt hn']
          simpa [mul_comm] using (div_le_iff₀ hdy).mp H
        have hx0 : d x = 0 := infDist_zero_of_mem hx
        have hi := (convex_ball x ε).isPreconnected.intermediate_value (mem_ball_self hε) hy
          hd.continuousOn (show 1 / a n ∈ Icc (d x) (d y) from ⟨hx0 ▸ (one_div_pos.mpr (ha n)).le,
            hrec⟩)
        obtain ⟨z, hz, hdz⟩ := hi
        have hp : f n z = a n := by
          simp [f, hdz, (ha n).ne']
        have H : ‖f n z‖ ≤ M := hball hz n
        rw [hp, Real.norm_eq_abs, abs_of_pos (ha n)] at H
        exact hM'.not_ge H
      · intro hbad
        by_contra hx
        apply hbad
        have hdx : 0 < d x := (hc.notMem_iff_infDist_pos hne).mp hx
        refine ⟨4 / d x, ?_⟩
        filter_upwards [hd.continuousAt.eventually (lt_mem_nhds (half_lt_self hdx))] with y hy
        intro n
        rw [Real.norm_eq_abs, abs_of_nonneg (nonneg n y)]
        by_cases hi : 2 ≤ a n * d y
        · rw [far hi]; exact div_nonneg (by norm_num) hdx.le
        · apply (cap n y).trans
          apply (le_div_iff₀ hdx).mpr
          have H := mul_lt_mul_of_pos_left hy (ha n)
          nlinarith only [H, lt_of_not_ge hi]
  · rintro ⟨f, hf, _, hz, rfl⟩
    have hb (x : ℝ) : ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M := by
      have ht : Tendsto (fun n ↦ f n x) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' ((hz x).mono fun _ h ↦ h.symm)
      obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ ht)
      exact ⟨M, fun n ↦ hM _ (mem_range_self n)⟩
    exact isClosed_compl_and_isNowhereDense_compl.mpr (open_dense_common_local_bound hf hb)

end MathlibExt.LocalBoundedness
