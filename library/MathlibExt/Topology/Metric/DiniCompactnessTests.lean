/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic.Linarith

/-!
# Dini tests for compactness and total boundedness

We test decreasing sequences of Lipschitz functions with values in the unit interval which
are eventually zero at each point. Allowing the Lipschitz constants to vary detects compactness;
fixing the constant at one detects total boundedness, without assuming completeness.
-/

public section

open Filter Set Metric
open scoped Topology NNReal

namespace MathlibExt.DiniTests

variable {X : Type*}

private def tailSet (u : ℕ → X) (n : ℕ) : Set X := u '' Ici n

private lemma mem_tail (u : ℕ → X) (n : ℕ) : u n ∈ tailSet u n :=
  mem_image_of_mem u (self_mem_Ici : n ∈ Ici n)

private lemma tail_ne (u : ℕ → X) (n : ℕ) : (tailSet u n).Nonempty := ⟨u n, mem_tail u n⟩

variable [MetricSpace X]

private lemma tail_dist_mono (u : ℕ → X) (x : X) : Monotone (fun n ↦ infDist x (tailSet u n)) :=
  fun _ j hij ↦ infDist_le_infDist_of_subset (image_mono (Ici_subset_Ici.mpr hij)) (tail_ne u j)

private lemma tent_lipschitz (u : ℕ → X) (n : ℕ) (r : ℝ) (K : ℝ≥0) :
    LipschitzWith K (fun x ↦ max 0 (r - K * infDist x (tailSet u n))) := by
  apply LipschitzWith.const_max
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  rw [Real.dist_eq, show r - K * infDist x (tailSet u n) - (r - K * infDist y (tailSet u n)) =
    (K : ℝ) * (infDist y (tailSet u n) - infDist x (tailSet u n)) by ring, abs_mul,
    abs_of_nonneg hK, abs_sub_comm, ← Real.dist_eq]
  apply mul_le_mul_of_nonneg_left _ hK
  simpa using (lipschitz_infDist_pt (tailSet u n)).dist_le_mul x y

omit [MetricSpace X] in
private lemma not_uniform_of_peaks {f : ℕ → X → ℝ} {r : ℝ} (hr : 0 < r) (u : ℕ → X)
    (hu : ∀ n, f n (u n) = r) : ¬TendstoUniformly f (fun _ ↦ 0) atTop := by
  intro H
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp H) r hr)
  have bad := hN N le_rfl (u N)
  simp [hu, Real.dist_eq, abs_of_pos hr] at bad

/-- **Compactness is detected by decreasing Lipschitz tests which eventually vanish pointwise.**
A metric space is compact if and only if every decreasing sequence of real functions taking
values in $[0,1]$, each Lipschitz with its own constant, converges uniformly to zero whenever
it is eventually zero at every point.

Source: proved here. Dini's forward assertion for a compact real interval and continuous
functions is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3, §6.2,
Exercise 6.2.10, p. 244, https://www.jirka.org/ra/. The compactness test is derived here. -/
theorem compactSpace_iff_dini_lipschitz_tests : CompactSpace X ↔
    ∀ f : ℕ → X → ℝ, (∀ n, ∃ K : ℝ≥0, LipschitzWith K (f n)) → Antitone f →
      (∀ n x, f n x ∈ Icc 0 1) → (∀ x, ∀ᶠ n in atTop, f n x = 0) →
      TendstoUniformly f (fun _ ↦ 0) atTop := by
  constructor
  · intro h f hL hm _ hz
    exact hm.tendstoUniformly_of_forall_tendsto (fun n ↦ (hL n).choose_spec.continuous)
      continuous_const (fun x ↦ (show (fun n ↦ f n x) =ᶠ[atTop] (fun _ ↦ 0) from hz x).tendsto)
  · intro H
    rw [← isCompact_univ_iff, isCompact_iff_isSeqCompact]
    intro u _
    by_contra miss
    have no (x : X) : ¬MapClusterPt x atTop u := fun h ↦ miss ⟨x, mem_univ x, h.tendsto_subseq⟩
    let f (n : ℕ) (x : X) := max 0 (1 - (n : ℝ) * infDist x (tailSet u n))
    have hm : Antitone f := by
      intro i j hij x
      apply max_le_max_left; apply sub_le_sub_left
      exact mul_le_mul (Nat.cast_le.mpr hij) (tail_dist_mono u x hij) infDist_nonneg (by positivity)
    have hz (x : X) : ∀ᶠ n in atTop, f n x = 0 := by
      obtain ⟨N, hN⟩ := not_forall.mp
        (fun h ↦ no x (mapClusterPt_atTop_iff_forall_mem_closure.mpr h))
      have hpos : 0 < infDist x (tailSet u N) :=
        (infDist_pos_iff_notMem_closure (tail_ne u N)).mp hN
      obtain ⟨k, hk⟩ := exists_nat_ge (1 / infDist x (tailSet u N))
      filter_upwards [eventually_ge_atTop (max N k)] with n hn
      have h₁ : 1 ≤ (n : ℝ) * infDist x (tailSet u N) := (div_le_iff₀ hpos).mp
        (hk.trans (Nat.cast_le.mpr ((le_max_right N k).trans hn)))
      exact max_eq_left (sub_nonpos.mpr (h₁.trans (mul_le_mul_of_nonneg_left
        (tail_dist_mono u x ((le_max_left N k).trans hn)) (by positivity))))
    have hu := H f (fun n ↦ ⟨n, tent_lipschitz u n 1 n⟩) hm
      (fun n x ↦ ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _
        (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg))⟩) hz
    exact not_uniform_of_peaks zero_lt_one u (fun n ↦ by
      simp [f, infDist_zero_of_mem (mem_tail u n)]) hu

/-- **With Lipschitz constant one, the same decreasing-function test detects total boundedness.**
A metric space is totally bounded if and only if every decreasing sequence of $1$-Lipschitz
real functions taking values in $[0,1]$ converges uniformly to zero whenever it is eventually
zero at every point. Completeness of the metric is not required.

Source: proved here. Compare Jiří Lebl, *Basic Analysis I*, v6.3, §6.2, Exercise 6.2.10,
p. 244, https://www.jirka.org/ra/, on uniform convergence in Dini's theorem. The fixed-constant
criterion for total boundedness is a separate result. -/
theorem totallyBounded_univ_iff_dini_one_lipschitz_tests : TotallyBounded (univ : Set X) ↔
    ∀ f : ℕ → X → ℝ, (∀ n, LipschitzWith 1 (f n)) → Antitone f →
      (∀ n x, f n x ∈ Icc 0 1) → (∀ x, ∀ᶠ n in atTop, f n x = 0) →
      TendstoUniformly f (fun _ ↦ 0) atTop := by
  constructor
  · intro ht f hL _ _ hz
    refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
    obtain ⟨T, hT, cover⟩ := Metric.totallyBounded_iff.mp ht ε hε
    filter_upwards [hT.eventually_all.mpr (fun y _ ↦ hz y)] with n hn
    intro x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (cover (mem_univ x))
    have H : dist (f n x) (f n y) ≤ dist x y := by simpa using (hL n).dist_le_mul x y
    rw [hn y hy, dist_comm] at H
    exact H.trans_lt (mem_ball.mp hxy)
  · intro H
    by_contra hnot
    rw [Metric.totallyBounded_iff] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have fresh (s : Finset X) : ∃ y : X, True ∧ ∀ x ∈ s, ε ≤ dist x y := by
      have no := hbad (s : Set X) s.finite_toSet
      obtain ⟨y, _, hy⟩ := not_subset.mp no
      refine ⟨y, trivial, fun x hx ↦ le_of_not_gt fun hxy ↦ hy ?_⟩
      exact mem_iUnion₂.mpr ⟨x, hx, mem_ball.mpr (dist_comm x y ▸ hxy)⟩
    obtain ⟨u, _, hsep⟩ := exists_seq_of_forall_finset_exists (fun _ : X ↦ True)
      (fun x y ↦ ε ≤ dist x y) (fun s _ ↦ fresh s)
    let r := min 1 (ε / 3)
    have hr : 0 < r := lt_min zero_lt_one (by positivity)
    let f (n : ℕ) (x : X) := max 0 (r - infDist x (tailSet u n))
    have hz (x : X) : ∀ᶠ n in atTop, f n x = 0 := by
      by_cases near : ∃ i, dist x (u i) < r
      · obtain ⟨i, hi⟩ := near
        filter_upwards [eventually_gt_atTop i] with n hn
        apply max_eq_left; apply sub_nonpos.mpr; apply (le_infDist (tail_ne u n)).mpr
        rintro _ ⟨j, hj, rfl⟩
        have h := hsep i j (hn.trans_le hj)
        have ht := dist_triangle_left (u i) (u j) x
        linarith [min_le_right (1 : ℝ) (ε / 3)]
      · exact .of_forall fun n ↦ max_eq_left (sub_nonpos.mpr ((le_infDist (tail_ne u n)).mpr
          (fun y ⟨j, _, e⟩ ↦ e ▸ le_of_not_gt (fun hj ↦ near ⟨j, hj⟩))))
    have hu := H f (fun n ↦ by simpa [f] using tent_lipschitz u n r 1)
      (fun i j hij x ↦ max_le_max_left _ (sub_le_sub_left (tail_dist_mono u x hij) _))
      (fun n x ↦ ⟨le_max_left _ _, max_le zero_le_one
        ((sub_le_self _ infDist_nonneg).trans (min_le_left _ _))⟩) hz
    exact not_uniform_of_peaks hr u (fun n ↦ by
      simp [f, infDist_zero_of_mem (mem_tail u n), hr.le]) hu

end MathlibExt.DiniTests
