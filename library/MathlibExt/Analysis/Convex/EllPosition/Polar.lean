/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.Bases
public import MathlibExt.Analysis.Convex.EllPosition.Pisier
public import MathlibExt.NumberTheory.ReverseMinkowski.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The polar body and the dual gauges of a position

For a symmetric convex body `K` in a finite-dimensional real inner product space, the polar
`K° = innerPolar K = {y | ∀ k ∈ K, ⟪k, y⟫ ≤ 1}` is again a symmetric convex body, and

* `⟪k, w⟫ ≤ gauge K k * gauge K° w`;
* `gauge K° w ≤ ⟪k, w⟫` for some `k ∈ K` (the support function is attained);
* for every `t < gauge K x` there is `y ∈ K°` with `t < ⟪x, y⟫` (Hahn–Banach).

For a linear isomorphism `A`, the functions `x ↦ gauge K (A x)` and
`y ↦ gauge K° ((A⁻¹)ᵀ y)` form a pair of dual gauges (`IsSymmBody.posGauges`). Finally,
measurable approximate norming selections exist (`exists_measurable_selection`).

## References

* G. Pisier, *The volume of convex bodies and Banach space geometry*, Cambridge University Press,
  1989 (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.ConvexGeometry

set_option autoImplicit false

open Metric Set MeasureTheory
open MathlibExt.GeometryOfNumbers (innerPolar convex_innerPolar neg_mem_innerPolar
  zero_mem_innerPolar isClosed_innerPolar ball_subset_innerPolar innerPolar_subset_closedBall)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace IsSymmBody

variable {K : Set E} (hK : IsSymmBody K)
include hK

variable [FiniteDimensional ℝ E]

/-- **Polar body of a symmetric convex body.** Let $E$ be a finite-dimensional real inner product
space and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for
every $x \in K$ and with the origin in its interior. Then the polar body $K^\circ$, the set of all
$y \in E$ with $\langle k, y\rangle \le 1$ for every $k \in K$, is again a symmetric convex body. -/
theorem isSymmBody_innerPolar : IsSymmBody (innerPolar K) := by
  obtain ⟨r, hr, hball⟩ := hK.exists_ball_subset
  obtain ⟨R, hR, hsub⟩ := hK.exists_subset_closedBall
  refine ⟨convex_innerPolar K, ?_, fun y hy ↦ neg_mem_innerPolar hK.symm hy, ?_⟩
  · exact Metric.isCompact_of_isClosed_isBounded (isClosed_innerPolar K)
      ((isBounded_closedBall).subset (innerPolar_subset_closedBall hr hball))
  · exact mem_interior.2 ⟨ball 0 R⁻¹, ball_subset_innerPolar hR hsub, isOpen_ball,
      mem_ball_self (inv_pos.2 hR)⟩

/-- **Inner-product bound from strict gauge bounds.** Let $E$ be a finite-dimensional real inner
product space and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with
$-x \in K$ for every $x \in K$ and with the origin in its interior. Let $K^\circ$ be the polar body
of $K$, the set of all $y \in E$ with $\langle k, y\rangle \le 1$ for every $k \in K$. For a set
$L \subseteq E$, $\lVert y\rVert_L = \inf\{t > 0 : y \in tL\}$ denotes the gauge of $L$ ($0$ when no
such $t$ exists). If $k, w \in E$ and real numbers $s, t$ satisfy $\lVert k\rVert_K < s$ and
$\lVert w\rVert_{K^\circ} < t$, then $\langle k, w\rangle \le s t$. -/
theorem inner_le_of_gauge_lt (k w : E) {s t : ℝ} (hs : gauge K k < s)
    (ht : gauge (innerPolar K) w < t) : ⟪k, w⟫ ≤ s * t := by
  obtain ⟨s', hs'0, hs's, hk'⟩ := exists_lt_of_gauge_lt hK.absorbent hs
  obtain ⟨t', ht'0, ht't, hw'⟩ := exists_lt_of_gauge_lt hK.isSymmBody_innerPolar.absorbent ht
  obtain ⟨k0, hk0, rfl⟩ := Set.mem_smul_set.1 hk'
  obtain ⟨w0, hw0, rfl⟩ := Set.mem_smul_set.1 hw'
  rw [real_inner_smul_left, real_inner_smul_right]
  have h1 := hw0 k0 hk0
  calc s' * (t' * ⟪k0, w0⟫) ≤ s' * (t' * 1) := by gcongr
    _ ≤ s * t := by nlinarith

/-- **Inner product bounded by the gauges of a body and of its polar.** Let $E$ be a
finite-dimensional real inner product space and $K \subseteq E$ a symmetric convex body, that is, a
compact convex set with $-x \in K$ for every $x \in K$ and with the origin in its interior. Let
$K^\circ$ be the polar body of $K$, the set of all $y \in E$ with $\langle k, y\rangle \le 1$ for
every $k \in K$. For a set $L \subseteq E$, $\lVert y\rVert_L = \inf\{t > 0 : y \in tL\}$ denotes
the gauge of $L$ ($0$ when no such $t$ exists). Then $\langle k, w\rangle \le \lVert k\rVert_K \,
\lVert w\rVert_{K^\circ}$ for all $k, w \in E$. -/
theorem inner_le_gauge_mul_gauge (k w : E) :
    ⟪k, w⟫ ≤ gauge K k * gauge (innerPolar K) w := by
  set a := gauge K k
  set b := gauge (innerPolar K) w
  have ha : 0 ≤ a := gauge_nonneg _
  have hb : 0 ≤ b := gauge_nonneg _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ := min 1 (ε / (a + b + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / (a + b + 1) := min_le_right _ _
  have h := hK.inner_le_of_gauge_lt k w (s := a + δ) (t := b + δ) (by linarith) (by linarith)
  have h2 : δ * (a + b + 1) ≤ ε := by
    rwa [le_div_iff₀ (by positivity)] at hδ2
  nlinarith

omit [FiniteDimensional ℝ E] in
/-- **Attainment of the polar gauge by a point of the body.** Let $E$ be a real inner product space
and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. Let $K^\circ$ be the polar body of $K$, the set of
all $y \in E$ with $\langle k, y\rangle \le 1$ for every $k \in K$. For a set $L \subseteq E$,
$\lVert y\rVert_L = \inf\{t > 0 : y \in tL\}$ denotes the gauge of $L$ ($0$ when no such $t$
exists). For every $w \in E$ there is $k \in K$ with
$\lVert w\rVert_{K^\circ} \le \langle k, w\rangle$. -/
theorem exists_mem_gauge_innerPolar_le (w : E) :
    ∃ k ∈ K, gauge (innerPolar K) w ≤ ⟪k, w⟫ := by
  obtain ⟨k₀, hk₀, hmax⟩ := hK.isCompact.exists_isMaxOn ⟨0, hK.zero_mem⟩
    (by fun_prop : Continuous fun k : E ↦ ⟪k, w⟫).continuousOn
  refine ⟨k₀, hk₀, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  set s := ⟪k₀, w⟫
  have hs0 : 0 ≤ s := by simpa using isMaxOn_iff.1 hmax 0 hK.zero_mem
  have hse : 0 < s + ε := by linarith
  refine gauge_le_of_mem hse.le (Set.mem_smul_set.2 ⟨(s + ε)⁻¹ • w, fun k hk ↦ ?_, ?_⟩)
  · rw [real_inner_smul_right]
    have := isMaxOn_iff.1 hmax k hk
    calc (s + ε)⁻¹ * ⟪k, w⟫ ≤ (s + ε)⁻¹ * s := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 := by rw [inv_mul_le_iff₀ hse]; linarith
  · rw [smul_smul, mul_inv_cancel₀ hse.ne', one_smul]

/-- **Points of the polar body that almost norm a vector.** Let $E$ be a finite-dimensional real
inner product space and $K \subseteq E$ a symmetric convex body, that is, a compact convex set with
$-x \in K$ for every $x \in K$ and with the origin in its interior. Let $K^\circ$ be the polar body
of $K$, the set of all $y \in E$ with $\langle k, y\rangle \le 1$ for every $k \in K$. For a set
$L \subseteq E$, $\lVert y\rVert_L = \inf\{t > 0 : y \in tL\}$ denotes the gauge of $L$ ($0$ when no
such $t$ exists). If $x \in E$ and $t$ is a real number with $t < \lVert x\rVert_K$, then there is
$y \in K^\circ$ with $t < \langle x, y\rangle$. -/
theorem exists_mem_innerPolar_lt (x : E) {t : ℝ} (ht : t < gauge K x) :
    ∃ y ∈ innerPolar K, t < ⟪x, y⟫ := by
  set g := gauge K x
  rcases lt_or_ge t 0 with ht0 | ht0
  · exact ⟨0, zero_mem_innerPolar K, by simpa using ht0⟩
  have hg : 0 < g := lt_of_le_of_lt ht0 ht
  set t' := max t (g / 2) with ht'def
  have ht'0 : 0 < t' := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have ht'g : t' < g := max_lt ht (by linarith)
  suffices h : ∃ y ∈ innerPolar K, t' < ⟪x, y⟫ by
    obtain ⟨y, hy, hxy⟩ := h
    exact ⟨y, hy, lt_of_le_of_lt (le_max_left _ _) hxy⟩
  set p := t'⁻¹ • x with hpdef
  have hp : p ∉ K := by
    intro hpK
    have h1 := gauge_le_one_of_mem hpK
    rw [hpdef, gauge_smul_of_nonneg (inv_nonneg.2 ht'0.le), smul_eq_mul,
      inv_mul_le_iff₀ ht'0, mul_one] at h1
    linarith
  obtain ⟨f, u, hfp, hfK⟩ := geometric_hahn_banach_point_closed hK.convex
    hK.isCompact.isClosed hp
  have hu : u < 0 := by simpa using hfK 0 hK.zero_mem
  set v := (InnerProductSpace.toDual ℝ E).symm f with hvdef
  have hv : ∀ z, ⟪z, v⟫ = f z := fun z ↦ by
    rw [real_inner_comm, hvdef, InnerProductSpace.toDual_symm_apply]
  refine ⟨(-u)⁻¹ • (-v), fun b hb ↦ ?_, ?_⟩
  · rw [real_inner_smul_right, inner_neg_right, hv]
    rw [inv_mul_le_iff₀ (by linarith), mul_one]
    linarith [hfK b hb]
  · have hx : x = t' • p := by rw [hpdef, smul_smul, mul_inv_cancel₀ ht'0.ne', one_smul]
    rw [hx, real_inner_smul_left, real_inner_smul_right, inner_neg_right, hv]
    have h1 : 1 < (-u)⁻¹ * -f p := by
      rw [lt_inv_mul_iff₀ (by linarith), mul_one]
      linarith
    nlinarith

/-- **The dual gauges of a position.** Let $E$ be a finite-dimensional real inner product space and
$K \subseteq E$ a symmetric convex body, that is, a compact convex set with $-x \in K$ for every
$x \in K$ and with the origin in its interior. Let $K^\circ$ be the polar body of $K$, the set of
all $y \in E$ with $\langle k, y\rangle \le 1$ for every $k \in K$. For a set $L \subseteq E$,
$\lVert y\rVert_L = \inf\{t > 0 : y \in tL\}$ denotes the gauge of $L$ ($0$ when no such $t$
exists). For an invertible continuous linear map $A : E \to E$, this is the pair of dual gauges
$N(x) = \lVert Ax\rVert_K$ and $H(y) = \lVert (A^{-1})^T y\rVert_{K^\circ}$, where $(A^{-1})^T$ is
the adjoint of $A^{-1}$ (its transpose in an orthonormal basis). They satisfy the axioms of a pair
of dual gauges: both are nonnegative, continuous, even, subadditive and bounded by a constant
multiple of the norm, $N$ is positively homogeneous, and $\langle x, y\rangle \le N(x) H(y)$.

Source: defined here. -/
noncomputable def posGauges (A : E ≃L[ℝ] E) : DualGauges E where
  N y := gauge K (A y)
  H y := gauge (innerPolar K) (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y)
  N_nonneg _ := gauge_nonneg _
  H_nonneg _ := gauge_nonneg _
  N_cont := hK.continuous_gauge.comp A.continuous
  H_cont := hK.isSymmBody_innerPolar.continuous_gauge.comp (ContinuousLinearMap.continuous _)
  N_neg y := by simp only [map_neg, hK.gauge_neg]
  H_neg y := by simp only [map_neg, hK.isSymmBody_innerPolar.gauge_neg]
  N_add x y := by simp only [map_add]; exact hK.gauge_add_le _ _
  H_add x y := by simp only [map_add]; exact hK.isSymmBody_innerPolar.gauge_add_le _ _
  N_smul c x hc := by simp only [map_smul, gauge_smul_of_nonneg hc, smul_eq_mul]
  N_le := by
    obtain ⟨r, hr, hball⟩ := hK.exists_ball_subset
    refine ⟨‖(A : E →L[ℝ] E)‖ / r, by positivity, fun x ↦ ?_⟩
    calc gauge K (A x) ≤ ‖A x‖ / r := gauge_le_norm_div hr hball _
      _ ≤ ‖(A : E →L[ℝ] E)‖ * ‖x‖ / r := by
          gcongr; exact (A : E →L[ℝ] E).le_opNorm x
      _ = ‖(A : E →L[ℝ] E)‖ / r * ‖x‖ := by ring
  H_le := by
    obtain ⟨R, hR, hsub⟩ := hK.exists_subset_closedBall
    set B := ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E)
    refine ⟨‖B‖ / R⁻¹, by positivity, fun x ↦ ?_⟩
    calc gauge (innerPolar K) (B x) ≤ ‖B x‖ / R⁻¹ :=
          gauge_le_norm_div (inv_pos.2 hR) (ball_subset_innerPolar hR hsub) _
      _ ≤ ‖B‖ * ‖x‖ / R⁻¹ := by gcongr; exact B.le_opNorm x
      _ = ‖B‖ / R⁻¹ * ‖x‖ := by ring
  inner_le x y := by
    have h := hK.inner_le_gauge_mul_gauge (A x)
      (ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y)
    have e : ⟪A x, ContinuousLinearMap.adjoint (A.symm : E →L[ℝ] E) y⟫ = ⟪x, y⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_right]; simp
    rwa [e] at h

end IsSymmBody

/-- **Measurable almost-norming selections.** Let $E$ be a finite-dimensional real inner product
space, with its Borel $\sigma$-algebra. Let $U \subseteq E$ contain $0$, let
$\Phi : E \to \mathbb{R}$ be continuous and nonnegative and $g : E \to E$ continuous, and suppose
that for every $x \in E$ and every real $t < \Phi(x)$ some $u \in U$ has
$t < \langle u, g(x)\rangle$. Then for every $\delta > 0$ there is a measurable map
$\sigma : E \to E$ with $\sigma(x) \in U$ and
$(1 - \delta) \Phi(x) \le \langle \sigma(x), g(x)\rangle$ for every $x \in E$. -/
theorem exists_measurable_selection [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {U : Set E} (hU0 : (0 : E) ∈ U) {Φ : E → ℝ} (hΦ : Continuous Φ) (hΦ0 : ∀ x, 0 ≤ Φ x)
    {g : E → E} (hg : Continuous g) (happrox : ∀ x, ∀ t < Φ x, ∃ u ∈ U, t < ⟪u, g x⟫)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ sel : E → E, Measurable sel ∧ (∀ x, sel x ∈ U) ∧ ∀ x, (1 - δ) * Φ x ≤ ⟪sel x, g x⟫ := by
  classical
  have : Nonempty U := ⟨⟨0, hU0⟩⟩
  obtain ⟨s, hs_count, hs_dense⟩ := TopologicalSpace.exists_countable_dense U
  obtain ⟨f, hf⟩ := hs_count.exists_eq_range hs_dense.nonempty
  let u : ℕ → E := fun n ↦ if n = 0 then 0 else (f (n - 1) : E)
  have huU : ∀ n, u n ∈ U := fun n ↦ by
    by_cases hn : n = 0
    · simp [u, hn, hU0]
    · simp only [u, hn, ↓reduceIte]; exact (f (n - 1)).2
  let p : E → ℕ → Prop := fun x n ↦ (1 - δ) * Φ x ≤ ⟪u n, g x⟫
  have hex : ∀ x, ∃ n, p x n := by
    intro x
    rcases (hΦ0 x).lt_or_eq with hpos | hzero
    · have ht : (1 - δ) * Φ x < Φ x := by nlinarith
      obtain ⟨w, hwU, hw⟩ := happrox x _ ht
      have hopen : IsOpen {z : U | (1 - δ) * Φ x < ⟪(z : E), g x⟫} :=
        isOpen_lt continuous_const ((continuous_subtype_val).inner continuous_const)
      obtain ⟨z, hzs, hz⟩ := hs_dense.exists_mem_open hopen ⟨⟨w, hwU⟩, hw⟩
      rw [hf] at hzs
      obtain ⟨m, rfl⟩ := hzs
      refine ⟨m + 1, ?_⟩
      simp only [p, u, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact hz.le
    · refine ⟨0, ?_⟩
      simp [p, u, ← hzero]
  let N : E → ℕ := fun x ↦ Nat.find (hex x)
  have hN : Measurable N := measurable_find hex fun n ↦
    measurableSet_le (by fun_prop) ((continuous_const.inner hg).measurable)
  refine ⟨fun x ↦ u (N x), (measurable_from_nat (f := u)).comp hN, fun x ↦ huU _,
    fun x ↦ Nat.find_spec (hex x)⟩

end MathlibExt.ConvexGeometry
