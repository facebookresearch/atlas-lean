/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.MetricSpace.Ultra.Basic

/-!
# Constant iterates and bounded separated ultrametrics

Equalization of all pairs after a prescribed number of steps can be read off from, and realized
by, a bounded ultrametric in which distinct points stay at distance at least one.
-/

public section

open Function Filter Topology
open scoped NNReal

namespace ContractingWith

/-- **A contraction iterate is constant once its diameter bound falls below the separation.**
Suppose distances in a metric space are bounded above by $D$ and distinct points are at least
$s$ apart. If $f$ is $k$-contracting and $k^n D<s$, all pairs have equal images after $n$
steps. No completeness or finiteness hypothesis is needed.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.10, p. 300,
https://www.jirka.org/ra/, asks about one step for the zero-or-one discrete metric. -/
theorem iterate_eq_of_pow_mul_lt_separation {X : Type*} [MetricSpace X] {f : X → X} {k : ℝ≥0}
    (hf : ContractingWith k f) {s D : ℝ} (hs : ∀ x y : X, x ≠ y → s ≤ dist x y)
    (hD : ∀ x y : X, dist x y ≤ D) {n : ℕ} (hn : (k : ℝ) ^ n * D < s) (x y : X) :
    f^[n] x = f^[n] y := by
  by_contra h
  have he := (hf.2.iterate n).dist_le_mul x y
  rw [NNReal.coe_pow] at he
  apply (hs _ _ h).not_gt
  exact (he.trans (mul_le_mul_of_nonneg_left (hD x y) (by positivity))).trans_lt hn

end ContractingWith

namespace Function

variable {X : Type*}

private noncomputable def bit (x y : X) : ℝ := by classical exact if x = y then 0 else 1

private noncomputable def orbitDist (f : X → X) (k : ℝ) : ℕ → X → X → ℝ
  | 0, x, y => bit x y
  | n + 1, x, y => max (bit x y) (orbitDist f k n (f x) (f y) / k)

private lemma orbit_diag (f : X → X) (k : ℝ) (n : ℕ) (x : X) : orbitDist f k n x x = 0 := by
  induction n generalizing x <;> simp [orbitDist, bit, *]

private lemma orbit_nonneg (f : X → X) (k : ℝ) (n : ℕ) (x y : X) : 0 ≤ orbitDist f k n x y := by
  have h : 0 ≤ bit x y := by unfold bit; split <;> norm_num
  cases n with
  | zero => exact h
  | succ n => exact h.trans (le_max_left ..)

private lemma orbit_gap (f : X → X) (k : ℝ) (n : ℕ) {x y : X} (h : x ≠ y) :
    1 ≤ orbitDist f k n x y := by
  have he : bit x y = 1 := by simp [bit, h]
  cases n with
  | zero => exact he.ge
  | succ n => exact he.ge.trans (le_max_left ..)

private lemma orbit_comm (f : X → X) (k : ℝ) (n : ℕ) (x y : X) :
    orbitDist f k n x y = orbitDist f k n y x := by
  have h (a b : X) : bit a b = bit b a := by
    by_cases he : a = b
    · subst b; rfl
    · simp [bit, he, Ne.symm he]
  induction n generalizing x y with
  | zero => exact h x y
  | succ n ih => rw [orbitDist, orbitDist, h x y, ih (f x) (f y)]

private lemma orbit_ultra (f : X → X) {k : ℝ} (hk : 0 < k) (n : ℕ) (x y z : X) :
    orbitDist f k n x z ≤ max (orbitDist f k n x y) (orbitDist f k n y z) := by
  have hb (a b c : X) : bit a c ≤ max (bit a b) (bit b c) := by
    by_cases h : a = b
    · subst b; exact le_max_right ..
    by_cases h' : b = c
    · subst c; exact le_max_left ..
    simp [bit, h, h']; split <;> norm_num
  induction n generalizing x y z with
  | zero => exact hb x y z
  | succ n ih =>
    simp only [orbitDist]
    apply max_le
    · exact (hb x y z).trans (max_le_max (le_max_left ..) (le_max_left ..))
    · have he := div_le_div_of_nonneg_right (ih (f x) (f y) (f z)) hk.le
      rw [← max_div_div_right hk.le] at he
      exact he.trans (max_le_max (le_max_right ..) (le_max_right ..))

private lemma orbit_bound (f : X → X) {k : ℝ} (hk : 0 < k) (h1 : k < 1) (n : ℕ) (x y : X) :
    orbitDist f k n x y ≤ k⁻¹ ^ n := by
  have hb (a b : X) : bit a b ≤ 1 := by unfold bit; split <;> norm_num
  have hq : 1 ≤ k⁻¹ := (one_le_inv₀ hk).mpr h1.le
  induction n generalizing x y with
  | zero => simpa [orbitDist] using hb x y
  | succ n ih =>
    apply max_le ((hb x y).trans (one_le_pow₀ hq))
    simpa [pow_succ, div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right (ih (f x) (f y)) (inv_nonneg.mpr hk.le)

private lemma orbit_stable (f : X → X) {k : ℝ} (n : ℕ) (x y : X)
    (h : f^[n + 1] x = f^[n + 1] y) : orbitDist f k (n + 1) x y = orbitDist f k n x y := by
  induction n generalizing x y with
  | zero =>
    have he : f x = f y := by simpa using h
    simp [orbitDist, he, bit]; split <;> norm_num
  | succ n ih =>
    change max _ (orbitDist f k (n + 1) (f x) (f y) / k) = max _ (orbitDist f k n (f x) (f y) / k)
    rw [ih (f x) (f y) (by simpa only [iterate_succ_apply f (n+1)] using h)]

/-- **Realizing a prescribed constant iterate by a bounded separated ultrametric.**
Fix $0<k<1$ and $n\ge0$. A self-map sends all points to the same value after $n+1$ steps
(in the pairwise sense) exactly when the set admits an ultrametric making the map
$k$-contracting with all nonzero distances between $1$ and $k^{-n}$. This is a choice of
metric on the set; no pre-existing topology is prescribed.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.10, p. 300,
https://www.jirka.org/ra/, asks only for constancy of a contraction in the discrete metric.
The weighted orbit distance and the characterization for multiple steps are proved here. -/
theorem constant_iterate_iff_bounded_ultrametric (f : X → X) {k : ℝ≥0} (hk : 0 < k)
    (h1 : k < 1) (n : ℕ) :
    (∀ x y, f^[n + 1] x = f^[n + 1] y) ↔
      ∃ d : MetricSpace X, letI := d
        IsUltrametricDist X ∧ ContractingWith k f ∧
          (∀ x y : X, x ≠ y → 1 ≤ dist x y) ∧ ∀ x y : X, dist x y ≤ (k : ℝ)⁻¹ ^ n := by
  have hp : 0 < (k : ℝ) := hk
  have hq : (k : ℝ) < 1 := h1
  constructor
  · intro h
    let d : MetricSpace X := {
      dist := orbitDist f k n
      dist_self := orbit_diag f k n
      dist_comm := orbit_comm f k n
      dist_triangle := fun x y z ↦ (orbit_ultra f hp n x y z).trans
        (max_le (le_add_of_nonneg_right (orbit_nonneg f k n y z))
          (le_add_of_nonneg_left (orbit_nonneg f k n x y)))
      eq_of_dist_eq_zero := fun {x y} he ↦ by
        by_contra hn
        exact (by norm_num : ¬ (1 : ℝ) ≤ 0) (he ▸ orbit_gap f k n hn) }
    refine ⟨d, ⟨orbit_ultra f hp n⟩, ⟨h1, LipschitzWith.of_dist_le_mul ?_⟩,
      fun x y hn ↦ orbit_gap f k n hn, orbit_bound f hp hq n⟩
    intro x y
    change orbitDist f k n (f x) (f y) ≤ (k : ℝ) * orbitDist f k n x y
    rw [mul_comm, ← div_le_iff₀ hp, ← orbit_stable f n x y (h x y)]
    exact le_max_right ..
  · rintro ⟨d, _, hf, hs, hD⟩
    let _ := d
    apply hf.iterate_eq_of_pow_mul_lt_separation hs hD
    rw [pow_succ', inv_pow, mul_inv_cancel_right₀ (pow_ne_zero n hp.ne')]
    exact hq

/-- **Minimum diameter bound when the first constant iterate is prescribed.**
Assume the $(n+1)$-st iterate of $f$ is constant on pairs but the $n$-th iterate separates
at least one pair. Among ultrametrics whose distinct points are at least one apart and in
which $f$ contracts by a fixed factor $0<k<1$, the least possible upper bound on all distances
is $k^{-n}$. The bound is attained, not just approached.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.6, Exercise 7.6.10, p. 300,
https://www.jirka.org/ra/, poses the special case of a contraction in the discrete metric,
not the optimization over possible metrics. -/
theorem isLeast_diameter_bound_of_first_constant_iterate (f : X → X) {k : ℝ≥0} (hk : 0 < k)
    (h1 : k < 1) (n : ℕ) (h : ∀ x y, f^[n + 1] x = f^[n + 1] y)
    (hprev : ∃ x y, f^[n] x ≠ f^[n] y) :
    IsLeast {D : ℝ | ∃ d : MetricSpace X, letI := d
      IsUltrametricDist X ∧ ContractingWith k f ∧
        (∀ x y : X, x ≠ y → 1 ≤ dist x y) ∧ ∀ x y : X, dist x y ≤ D} ((k : ℝ)⁻¹ ^ n) := by
  refine ⟨(constant_iterate_iff_bounded_ultrametric f hk h1 n).mp h, ?_⟩
  rintro D ⟨d, _, hf, hs, hD⟩
  let _ := d
  obtain ⟨x, y, hxy⟩ := hprev
  have he := (hf.2.iterate n).dist_le_mul x y
  rw [NNReal.coe_pow] at he
  rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos (show 0 < (k : ℝ) from hk) _), mul_comm]
  exact (hs _ _ hxy).trans (he.trans (mul_le_mul_of_nonneg_left (hD x y) (by positivity)))

end Function
