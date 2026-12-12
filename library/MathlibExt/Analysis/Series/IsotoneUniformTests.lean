/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith

/-!
# When pointwise convergence of a series of increasing functions is uniform

The two endpoints of a real interval can bound all its points. On a general preorder a weaker
condition is enough: every sequence must have infinitely many visits below some point, and
infinitely many above some point. These two bounds need not apply to the same indices.
-/

public section

open Filter Finset
open scoped Topology

namespace MathlibExt.IsotoneConvergence

variable {X : Type*} [Preorder X]

local macro "UpVisits" A:term:arg : term => `(∀ z : ℕ → $A, ∃ a : $A, ∃ᶠ n in atTop, z n ≤ a)
local macro "DownVisits" A:term:arg : term => `(∀ z : ℕ → $A, ∃ a : $A, ∃ᶠ n in atTop, a ≤ z n)

private lemma uniform_upper (cap : UpVisits X) {g : ℕ → X → ℝ} (hm : ∀ n, Monotone (g n))
    (hl : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, g n x < ε := by
  by_contra h
  have bad := frequently_atTop.mp (not_eventually.mp h)
  simp only [not_forall, not_lt] at bad
  choose k hk z hz using bad
  obtain ⟨a, ha⟩ := cap z
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hl a).eventually_lt_const hε)
  obtain ⟨i, hi, hia⟩ := frequently_atTop.mp ha N
  exact (hN (k i) (hi.trans (hk i))).not_ge ((hz i).trans (hm _ hia))

private lemma upper_of_tests
    (test : ∀ g : ℕ → X → ℝ, (∀ n, Monotone (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = 0) →
      TendstoUniformly g (fun _ ↦ 0) atTop) : UpVisits X := by
  classical
  intro z; by_contra miss
  let g (n : ℕ) (x : X) : ℝ := if z n ≤ x then 1 else 0
  have hm (n : ℕ) : Monotone (g n) := by
    intro x y hxy; by_cases h : z n ≤ x
    · simp [g, h, h.trans hxy]
    · simp [g, h]; split <;> norm_num
  have hz (x : X) : ∀ᶠ n in atTop, g n x = 0 :=
    (not_frequently.mp (fun h ↦ miss ⟨x, h⟩)).mono fun n hn ↦ by simp [g, hn]
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformly_iff.mp (test g hm hz)) 1 zero_lt_one).exists
  have bad := hn (z n); simp [g, Real.dist_eq] at bad

private lemma bounds_of_tests
    (test : ∀ g : ℕ → X → ℝ, (∀ n, Monotone (g n)) → (∀ x, ∀ᶠ n in atTop, g n x = 0) →
      TendstoUniformly g (fun _ ↦ 0) atTop) : (UpVisits X) ∧ (DownVisits X) := by
  refine ⟨upper_of_tests test, upper_of_tests (X := Xᵒᵈ) ?_⟩
  intro g hm hz
  have h := test (fun n x ↦ -g n x)
    (fun n _ _ hxy ↦ neg_le_neg (hm n hxy)) (fun x ↦ (hz x).mono fun n e ↦ by simp [e])
  exact Metric.tendstoUniformly_iff.mpr fun ε hε ↦ by
    filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn x
    have e : dist (0 : ℝ) (-g n x) < ε := hn x
    simpa only [Real.dist_eq, zero_sub, neg_neg, abs_neg] using e

/-- **Order bounds on infinitely many visits characterize uniform convergence to zero.**
On a preorder, every pointwise-null sequence of increasing real functions converges uniformly
to zero if and only if every sequence of domain points lies below some point infinitely often
and above some point infinitely often. The points furnishing the two bounds may differ.

Source: proved here. Related: Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.9,
p. 152, https://www.jirka.org/ra/, concerns series of increasing functions on the unit interval. -/
theorem uniformly_null_monotone_iff_visits :
    (∀ g : ℕ → X → ℝ, (∀ n, Monotone (g n)) → (∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 0)) →
      TendstoUniformly g (fun _ ↦ 0) atTop) ↔ (UpVisits X) ∧ (DownVisits X) := by
  constructor
  · intro H
    apply bounds_of_tests; intro g hm hz
    exact H g hm (fun x ↦ (show (fun n ↦ g n x) =ᶠ[atTop] (fun _ ↦ 0) from hz x).tendsto)
  · rintro ⟨up, down⟩ g hm hl
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have lo := uniform_upper (X := Xᵒᵈ) down (g := fun n x ↦ -g n x)
      (fun n _ _ hxy ↦ neg_le_neg (hm n hxy)) (fun x ↦ by simpa using (hl x).neg) hε
    filter_upwards [uniform_upper up hm hl hε, lo] with n hn hn' x
    rw [Real.dist_eq, zero_sub, abs_neg, abs_lt]
    exact ⟨neg_lt.mp (hn' x), hn x⟩

/-- **The order criterion also characterizes uniform convergence of series of increasing terms.**
For a preorder, consider real series whose terms are increasing in the domain variable. Every
such series whose ordinary partial sums converge pointwise converges uniformly in that same
order exactly when each sequence of domain points admits both an upper bound for infinitely
many terms and a lower bound for infinitely many terms, possibly at different indices.

Source: proved here. Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.9, p. 152,
https://www.jirka.org/ra/, asks for the implication from pointwise to uniform convergence on
$[0,1]$. The exact condition on the preorder is a separate result. -/
theorem uniformly_convergent_monotone_series_iff_visits :
    (∀ (f : ℕ → X → ℝ) (F : X → ℝ), (∀ n, Monotone (f n)) →
      (∀ x, Tendsto (fun N ↦ ∑ n ∈ range N, f n x) atTop (𝓝 (F x))) →
      TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) F atTop) ↔
      (UpVisits X) ∧ (DownVisits X) := by
  constructor
  · intro H; apply bounds_of_tests; intro g hm hz
    choose N hN using fun x ↦ eventually_atTop.mp (hz x)
    let S (n : ℕ) (x : X) := ∑ j ∈ range n, g j x
    let F (x : X) := S (N x) x
    have hF (x : X) : Tendsto (fun n ↦ S n x) atTop (𝓝 (F x)) := by
      apply EventuallyEq.tendsto; filter_upwards [eventually_ge_atTop (N x)] with n hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      simp [S, F, sum_range_add, hN x]
    have hu := Metric.tendstoUniformly_iff.mp (H g F hm hF)
    apply Metric.tendstoUniformly_iff.mpr; intro ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hu (ε / 2) (half_pos hε))
    filter_upwards [eventually_ge_atTop M] with n hn x
    have h₀ := hM n hn x
    have h₁ := hM (n + 1) (by omega) x
    rw [Real.dist_eq] at h₀ h₁ ⊢
    rw [sum_range_succ] at h₁
    rw [zero_sub, abs_neg, abs_lt]
    constructor <;>
      linarith [(abs_lt.mp h₀).1, (abs_lt.mp h₀).2, (abs_lt.mp h₁).1, (abs_lt.mp h₁).2]
  · intro bounds f F hm hF
    let S (n : ℕ) (x : X) := ∑ j ∈ range n, f j x
    let R (n : ℕ) (x : X) := F x - S n x
    have tails (n : ℕ) (x : X) :
        Tendsto (fun m ↦ ∑ j ∈ range m, f (n + j) x) atTop (𝓝 (R n x)) := by
      have he := ((hF x).comp (tendsto_add_atTop_nat n)).sub_const (S n x)
      exact he.congr fun m ↦ by simp [S, Nat.add_comm m n, sum_range_add]
    have hR (n : ℕ) : Monotone (R n) := fun _ _ hxy ↦ le_of_tendsto_of_tendsto'
      (tails n _) (tails n _) (fun m ↦ sum_le_sum fun j _ ↦ hm (n + j) hxy)
    have hu := (uniformly_null_monotone_iff_visits.mpr bounds) R hR (fun x ↦ by
      simpa [R, S] using (tendsto_const_nhds (x := F x)).sub (hF x))
    apply Metric.tendstoUniformly_iff.mpr; intro ε hε
    simpa only [R, S, Real.dist_eq, zero_sub, abs_neg] using Metric.tendstoUniformly_iff.mp hu ε hε

private lemma upVisits_iff_finite [Countable X] :
    (UpVisits X) ↔ ∃ T : Finset X, ∀ x, ∃ t ∈ T, x ≤ t := by
  classical
  constructor
  · intro cap
    rcases isEmpty_or_nonempty X with h | h
    · exact ⟨∅, fun x ↦ isEmptyElim x⟩
    obtain ⟨e, he⟩ := exists_surjective_nat X
    by_contra miss
    have outside (n : ℕ) : ∃ v : X, ∀ i ≤ n, ¬v ≤ e i := by
      by_contra! hh
      refine miss ⟨(range (n + 1)).image e, fun x ↦ ?_⟩
      obtain ⟨i, hi, hx⟩ := hh x
      exact ⟨e i, mem_image_of_mem _ (mem_range.mpr (by omega)), hx⟩
    choose z hz using outside
    obtain ⟨a, ha⟩ := cap z
    obtain ⟨i, rfl⟩ := he a
    obtain ⟨j, hj, hle⟩ := frequently_atTop.mp ha i
    exact hz j i hj hle
  · rintro ⟨T, hT⟩ z
    have h : ∀ᶠ n : ℕ in atTop, ∃ t ∈ T, z n ≤ t := .of_forall fun n ↦ hT (z n)
    obtain ⟨t, _, ht⟩ := T.frequently_exists.mp h.frequently
    exact ⟨t, ht⟩

/-- **Countable domains admit a finite endpoint criterion for increasing series.**
For a countable preorder, every pointwise-convergent series of increasing real terms converges
uniformly in the order of its partial sums exactly when there is both a finite cofinal subset
and a finite coinitial subset: every domain point lies below a member of the first and above
a member of the second.

Source: proved here. Compare Jiří Lebl, *Basic Analysis II*, v6.3, §11.2, Exercise 11.2.9,
p. 152, https://www.jirka.org/ra/, on the sufficient endpoint condition of the unit interval. -/
theorem countable_uniform_series_iff_finite_bounds [Countable X] :
    (∀ (f : ℕ → X → ℝ) (F : X → ℝ), (∀ n, Monotone (f n)) →
      (∀ x, Tendsto (fun N ↦ ∑ n ∈ range N, f n x) atTop (𝓝 (F x))) →
      TendstoUniformly (fun N x ↦ ∑ n ∈ range N, f n x) F atTop) ↔
      (∃ T : Finset X, ∀ x, ∃ t ∈ T, x ≤ t) ∧ (∃ B : Finset X, ∀ x, ∃ b ∈ B, b ≤ x) := by
  let : Countable Xᵒᵈ := ‹Countable X›
  exact uniformly_convergent_monotone_series_iff_visits.trans
    (and_congr upVisits_iff_finite (upVisits_iff_finite (X := Xᵒᵈ)))

end MathlibExt.IsotoneConvergence
