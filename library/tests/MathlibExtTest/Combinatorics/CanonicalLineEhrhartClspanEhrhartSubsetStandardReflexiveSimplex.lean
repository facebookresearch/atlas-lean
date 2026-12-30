/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.CanonicalLineEhrhartClspanEhrhartSubsetStandardReflexiveSimplex

/-!
# Tests for Ehrhart CL-spans of reflexive polytopes in dimension at most nine

The comparison theorem is applied to two families of reflexive polytopes whose Ehrhart polynomials
are computed here: the cubes `[-1, 1] ^ d` for `1 ≤ d ≤ 9`, with Ehrhart polynomial
`(2 * X + 1) ^ d`, and the square with vertices `(±1, 0)` and `(0, ±1)`, with Ehrhart polynomial
`2 * X ^ 2 + 2 * X + 1`, whose CL-span is a segment of positive length.
-/

namespace MathlibExtTest.Combinatorics
namespace CanonicalLineEhrhartClspanEhrhartSubsetStandardReflexiveSimplex

open MetaMathlibExt Polynomial

/-- A set given as the unit ball of a continuous, positively homogeneous and definite function
whose values at integer points do not lie strictly between consecutive natural numbers. -/
private structure IsUnitBall {d : ℕ} (P : Set (Fin d → ℝ)) (N : (Fin d → ℝ) → ℝ) : Prop where
  continuous : Continuous N
  smul : ∀ r : ℝ, 0 ≤ r → ∀ x, N (r • x) = r * N x
  mem : ∀ x, x ∈ P ↔ N x ≤ 1
  eq_zero : ∀ x, N x ≤ 0 → x = 0
  step : ∀ (z : Fin d → ℤ) (t : ℕ), N (latticePointToReal z) < t + 1 → N (latticePointToReal z) ≤ t

private lemma IsUnitBall.zero {d : ℕ} {P : Set (Fin d → ℝ)} {N : (Fin d → ℝ) → ℝ}
    (h : IsUnitBall P N) : N 0 = 0 := by simpa using h.smul 0 le_rfl 0

private lemma IsUnitBall.dilate {d : ℕ} {P : Set (Fin d → ℝ)} {N : (Fin d → ℝ) → ℝ}
    (h : IsUnitBall P N) (t : ℕ) : polytopeDilate t P = {x | N x ≤ t} := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : N ((t : ℝ) • y) = t * N y := h.smul t (Nat.cast_nonneg t) y
    change N ((t : ℝ) • y) ≤ t
    rw [this]
    exact mul_le_of_le_one_right (Nat.cast_nonneg t) ((h.mem y).mp hy)
  · intro hx
    change N x ≤ t at hx
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · refine ⟨0, (h.mem 0).mpr (by rw [h.zero]; exact zero_le_one), ?_⟩
      rw [h.eq_zero x (by simpa using hx)]
      funext i
      simp
    · have ht0 : (0 : ℝ) < t := by positivity
      refine ⟨(t : ℝ)⁻¹ • x, (h.mem _).mpr ?_, ?_⟩
      · rw [h.smul _ (inv_nonneg.mpr ht0.le), inv_mul_le_iff₀ ht0, mul_one]
        exact hx
      · funext i
        simp [ht0.ne']

private lemma IsUnitBall.interior_dilate {d : ℕ} {P : Set (Fin d → ℝ)} {N : (Fin d → ℝ) → ℝ}
    (h : IsUnitBall P N) {t : ℕ} (ht : 1 ≤ t) :
    interior (polytopeDilate t P) = {x | N x < t} := by
  have ht0 : (0 : ℝ) < t := by positivity
  rw [h.dilate]
  have hsub : {x | N x < t} ⊆ {x | N x ≤ t} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  refine Set.Subset.antisymm (fun x hx => ?_)
    (interior_maximal hsub (isOpen_lt h.continuous continuous_const))
  by_contra hcon
  have hNx : (t : ℝ) ≤ N x := not_lt.mp hcon
  have hc : Filter.Tendsto (fun r : ℝ => r • x) (nhdsWithin 1 (Set.Ioi 1)) (nhds x) := by
    have : ContinuousAt (fun r : ℝ => r • x) 1 := by fun_prop
    simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hr, hr1⟩ := ((hc.eventually (isOpen_interior.mem_nhds hx)).and
    self_mem_nhdsWithin).exists
  have hr1' : (1 : ℝ) < r := hr1
  have h1 : N (r • x) ≤ t := interior_subset hr
  rw [h.smul r (by linarith)] at h1
  nlinarith

private lemma IsUnitBall.isReflexive {d : ℕ} {P : Set (Fin d → ℝ)} {N : (Fin d → ℝ) → ℝ}
    (h : IsUnitBall P N) : IsReflexive P := by
  refine ⟨0, ?_, fun t ht x => ?_⟩
  · have h1 := h.interior_dilate le_rfl
    rw [polytopeDilate_one] at h1
    rw [IsLatticePoint, h1]
    change N _ < _
    have : (fun i : Fin d => (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := by
      funext i
      simp
    rw [this, h.zero]
    simp
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [IsLatticePoint, h.interior_dilate ht]
    simp only [Nat.add_sub_cancel, Pi.zero_apply, zero_add, IsLatticePoint, h.dilate]
    constructor
    · intro hx
      have hx' : N (latticePointToReal x) < (s + 1 : ℕ) := hx
      rw [Nat.cast_add_one] at hx'
      exact ⟨x, h.step x s hx', rfl⟩
    · rintro ⟨y, hy, rfl⟩
      have hy' : N (latticePointToReal y) ≤ s := hy
      change N (latticePointToReal y) < (s + 1 : ℕ)
      push_cast
      linarith

private lemma IsUnitBall.count {d : ℕ} {P : Set (Fin d → ℝ)} {N : (Fin d → ℝ) → ℝ}
    (h : IsUnitBall P N) (k : ℕ) :
    ordinaryEhrhartCount d {x : Fin d → ℚ | (fun i => (x i : ℝ)) ∈ P} k =
      {z : Fin d → ℤ | N (latticePointToReal z) ≤ k}.ncard := by
  have hinj : Function.Injective fun (z : Fin d → ℤ) (i : Fin d) => (z i : ℚ) := fun z z' h =>
    funext fun i => Int.cast_injective (congrFun h i)
  rw [← Set.ncard_image_of_injective _ hinj, ordinaryEhrhartCount]
  congr 1
  ext q
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, z, hz⟩
    refine ⟨z, ?_, hz⟩
    have hzx : latticePointToReal z = (k : ℝ) • fun i => (x i : ℝ) := by
      funext i
      have h1 : (z i : ℚ) = k * x i := congrFun hz i
      change ((z i : ℤ) : ℝ) = k * ((x i : ℚ) : ℝ)
      exact_mod_cast h1
    change N _ ≤ _
    rw [hzx, h.smul _ (Nat.cast_nonneg k)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg k) ((h.mem _).mp hx)
  · rintro ⟨z, hz, rfl⟩
    refine ⟨?_, z, rfl⟩
    change N _ ≤ _ at hz
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h0 := h.eq_zero _ (by simpa using hz)
      have hz0 : z = 0 := funext fun i => by
        have : ((z i : ℤ) : ℝ) = 0 := congrFun h0 i
        exact_mod_cast this
      refine ⟨0, (h.mem _).mpr ?_, by
        rw [hz0]
        funext i
        simp⟩
      have : (fun i : Fin d => (((0 : Fin d → ℚ) i : ℚ) : ℝ)) = 0 := by
        funext i
        simp
      rw [this, h.zero]
      exact zero_le_one
    · have hk0 : (0 : ℝ) < k := by positivity
      have hk1 : (k : ℚ) ≠ 0 := by positivity
      refine ⟨fun i => (z i : ℚ) / k, (h.mem _).mpr ?_, funext fun i => mul_div_cancel₀ _ hk1⟩
      have : (fun i => (((z i : ℚ) / k : ℚ) : ℝ)) = (k : ℝ)⁻¹ • latticePointToReal z := by
        funext i
        simp [latticePointToReal, div_eq_inv_mul]
      rw [this, h.smul _ (inv_nonneg.mpr hk0.le), inv_mul_le_iff₀ hk0, mul_one]
      exact hz

/-! ## Cubes -/

/-- The vertices of the cube `[-1, 1] ^ d`. -/
private def cubeVertices (d : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => {-1, 1}

private lemma cube_eq (d : ℕ) (x : Fin d → ℝ) :
    x ∈ latticePolytope (cubeVertices d) ↔ ‖x‖ ≤ 1 := by
  have himg : latticePointToReal '' (cubeVertices d : Set (Fin d → ℤ)) =
      Set.univ.pi fun _ => ({-1, 1} : Set ℝ) := by
    ext y
    simp only [cubeVertices, Set.mem_image, Finset.mem_coe, Fintype.mem_piFinset,
      Finset.mem_insert, Finset.mem_singleton, Set.mem_univ_pi, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, hz, rfl⟩ i
      rcases hz i with h | h <;> simp [latticePointToReal, h]
    · intro hy
      choose z hz using fun i => show ∃ n : ℤ, (n = -1 ∨ n = 1) ∧ (n : ℝ) = y i by
        rcases hy i with h | h
        exacts [⟨-1, by simp [h]⟩, ⟨1, by simp [h]⟩]
      exact ⟨z, fun i => (hz i).1, funext fun i => (hz i).2⟩
  rw [latticePolytope, himg, convexHull_pi, pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Set.mem_univ_pi, convexHull_pair, segment_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num),
    Set.mem_Icc, Real.norm_eq_abs, abs_le]

private lemma cube_isUnitBall (d : ℕ) : IsUnitBall (latticePolytope (cubeVertices d)) (‖·‖) where
  continuous := continuous_norm
  smul r hr x := by rw [norm_smul, Real.norm_of_nonneg hr]
  mem := cube_eq d
  eq_zero x hx := norm_le_zero_iff.mp hx
  step z t hz := by
    rw [pi_norm_lt_iff (by positivity)] at hz
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 := hz i
    simp only [latticePointToReal, Real.norm_eq_abs] at h1 ⊢
    have h2 : |z i| < t + 1 := by exact_mod_cast h1
    exact_mod_cast Int.lt_add_one_iff.mp h2

private lemma cube_counts (d : ℕ) : EhrhartCounts (cubeVertices d) ((2 * X + 1) ^ d) := by
  intro k
  have hset : {z : Fin d → ℤ | ‖latticePointToReal z‖ ≤ k} =
      (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(k : ℤ)) k : Finset (Fin d → ℤ)) := by
    ext z
    simp only [Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg k), Finset.mem_coe,
      Fintype.mem_piFinset, Finset.mem_Icc, latticePointToReal, Real.norm_eq_abs, abs_le]
    exact forall_congr' fun i => by norm_cast
  rw [(cube_isUnitBall d).count k, hset, Set.ncard_coe_finset, Fintype.card_piFinset_const,
    Int.card_Icc, show ((k : ℤ) + 1 - -(k : ℤ)).toNat = 2 * k + 1 by omega]
  simp

/-- The theorem applied to the cube in every dimension from one to nine: the point `-1 / 2` is in
the CL-span of the Ehrhart polynomial of the standard reflexive simplex. -/
example {d : ℕ} (h1 : 1 ≤ d) (hd : d ≤ 9) (E' : ℂ[X])
    (hE' : EhrhartCounts (standardReflexiveSimplexVertices d) E') :
    (-(1 / 2) : ℂ) ∈ clspan E' := by
  refine clspan_ehrhart_subset_standardReflexiveSimplex hd (cubeVertices d)
    (cube_isUnitBall d).isReflexive _ E' (cube_counts d) hE' (subset_convexHull ℝ _ ⟨?_, ?_⟩)
  · have hne : (2 * X + 1 : ℂ[X]) ^ d ≠ 0 := pow_ne_zero d fun h => by
      simpa using congrArg (eval 0) h
    rw [mem_roots hne, IsRoot.def, eval_pow]
    simp [show d ≠ 0 by omega]
  · simp [canonicalLine]

/-! ## The square with vertices on the axes -/

/-- The points `(±1, 0)` and `(0, ±1)`. -/
private def crossVertices : Finset (Fin 2 → ℤ) := {![1, 0], ![-1, 0], ![0, 1], ![0, -1]}

private lemma cross_eq (x : Fin 2 → ℝ) :
    x ∈ latticePolytope crossVertices ↔ |x 0| + |x 1| ≤ 1 := by
  constructor
  · intro hx
    refine convexHull_min (t := {x : Fin 2 → ℝ | |x 0| + |x 1| ≤ 1}) ?_ ?_ hx
    · rintro _ ⟨z, hz, rfl⟩
      simp only [crossVertices, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [latticePointToReal]
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
      have h : ∀ i, |a * x i + b * y i| ≤ a * |x i| + b * |y i| := fun i =>
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
      nlinarith [h 0, h 1]
  · intro hx
    have hmem : ∀ z ∈ crossVertices, latticePointToReal z ∈
        latticePointToReal '' (crossVertices : Set (Fin 2 → ℤ)) := fun z hz => ⟨z, hz, rfl⟩
    have hp := fun a : ℝ => max_zero_add_max_neg_zero_eq_abs_self a
    have hm := fun a : ℝ => max_zero_sub_eq_self a
    refine mem_convexHull_of_exists_fintype
      ![max (x 0) 0 + (1 - |x 0| - |x 1|) / 4, max (-x 0) 0 + (1 - |x 0| - |x 1|) / 4,
        max (x 1) 0 + (1 - |x 0| - |x 1|) / 4, max (-x 1) 0 + (1 - |x 0| - |x 1|) / 4]
      ![latticePointToReal ![1, 0], latticePointToReal ![-1, 0], latticePointToReal ![0, 1],
        latticePointToReal ![0, -1]] ?_ ?_ ?_ ?_
    · have hs : 0 ≤ (1 - |x 0| - |x 1|) / 4 := by linarith
      intro i
      fin_cases i <;> exact add_nonneg (le_max_right _ _) hs
    · simp only [Fin.sum_univ_four, Matrix.cons_val]
      linarith [hp (x 0), hp (x 1)]
    · intro i
      fin_cases i <;> exact hmem _ (by simp [crossVertices])
    · funext i
      simp only [Fin.sum_univ_four, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        latticePointToReal]
      fin_cases i
      · simp
        linarith [hm (x 0)]
      · simp
        linarith [hm (x 1)]

private lemma cross_isUnitBall :
    IsUnitBall (latticePolytope crossVertices) fun x => |x 0| + |x 1| where
  continuous := by fun_prop
  smul r hr x := by
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr]
    ring
  mem := cross_eq
  eq_zero x hx := by
    have h0 : |x 0| = 0 := by linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    have h1 : |x 1| = 0 := by linarith [abs_nonneg (x 0), abs_nonneg (x 1)]
    funext i
    fin_cases i
    exacts [abs_eq_zero.mp h0, abs_eq_zero.mp h1]
  step z t hz := by
    simp only [latticePointToReal] at hz ⊢
    have h : |z 0| + |z 1| < t + 1 := by exact_mod_cast hz
    exact_mod_cast Int.lt_add_one_iff.mp h

private lemma sum_odd (K : ℤ) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), (2 * (K - |(m : ℤ)|) + 1) = (n + 1) * (2 * K + 1 - n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.abs_cast]
    push_cast
    ring

private lemma cross_counts : EhrhartCounts crossVertices (2 * X ^ 2 + 2 * X + 1) := by
  intro k
  let S : Finset (Σ _ : ℤ, ℤ) := (Finset.Icc (-(k : ℤ)) k).sigma fun a =>
    Finset.Icc (-((k : ℤ) - |a|)) (k - |a|)
  have hinj : Function.Injective fun p : Σ _ : ℤ, ℤ => (![p.1, p.2] : Fin 2 → ℤ) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    have h0 : a = a' := congrFun h 0
    have h1 : b = b' := congrFun h 1
    rw [h0, h1]
  have hset : {z : Fin 2 → ℤ | |latticePointToReal z 0| + |latticePointToReal z 1| ≤ k} =
      (fun p : Σ _ : ℤ, ℤ => (![p.1, p.2] : Fin 2 → ℤ)) '' (S : Set (Σ _ : ℤ, ℤ)) := by
    ext z
    have hz : |latticePointToReal z 0| + |latticePointToReal z 1| ≤ k ↔
        |z 0| + |z 1| ≤ k := by
      simp only [latticePointToReal]
      norm_cast
    rw [Set.mem_ofPred_eq, hz]
    constructor
    · intro h
      refine ⟨⟨z 0, z 1⟩, ?_, funext fun i => by fin_cases i <;> rfl⟩
      simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_Icc]
      exact ⟨abs_le.mp (by linarith [abs_nonneg (z 1)]), abs_le.mp (by linarith)⟩
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      simp only [S, Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_Icc] at hp
      have := abs_le.mpr hp.2
      simp only [Matrix.cons_val]
      linarith
  have hcard : (S.card : ℤ) = 2 * k ^ 2 + 2 * k + 1 := by
    rw [Finset.card_sigma, Nat.cast_sum, Finset.sum_congr rfl (g := fun a : ℤ =>
      2 * ((k : ℤ) - |a|) + 1) fun a ha => ?_, Finset.sum_Icc_of_even_eq_range (fun a => by
        simp only [abs_neg]), sum_odd]
    · simp
      ring
    · have := abs_le.mpr (Finset.mem_Icc.mp ha)
      rw [Int.card_Icc]
      omega
  rw [cross_isUnitBall.count k, hset, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  have : (S.card : ℂ) = ((S.card : ℤ) : ℂ) := by simp
  rw [this, hcard]
  simp

/-- The theorem applied to the square with vertices on the axes: the whole segment between
`-1 / 2 - I / 2` and `-1 / 2 + I / 2` is in the CL-span of the Ehrhart polynomial of the standard
reflexive triangle. -/
example (E' : ℂ[X]) (hE' : EhrhartCounts (standardReflexiveSimplexVertices 2) E') :
    segment ℝ (-(1 / 2) - Complex.I / 2) (-(1 / 2) + Complex.I / 2) ⊆ clspan E' := by
  have hroot : ∀ z : ℂ, (z = -(1 / 2) - Complex.I / 2 ∨ z = -(1 / 2) + Complex.I / 2) →
      z ∈ clspan (2 * X ^ 2 + 2 * X + 1) := by
    intro z hz
    refine subset_convexHull ℝ _ ⟨?_, ?_⟩
    · have hne : (2 * X ^ 2 + 2 * X + 1 : ℂ[X]) ≠ 0 := fun h => by
        simpa using congrArg (eval 0) h
      rw [mem_roots hne, IsRoot.def]
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
      rcases hz with rfl | rfl <;> linear_combination (1 / 2 : ℂ) * Complex.I_sq
    · rcases hz with rfl | rfl <;> simp [canonicalLine]
  exact ((convex_convexHull ℝ _).segment_subset (hroot _ (.inl rfl)) (hroot _ (.inr rfl))).trans
    (clspan_ehrhart_subset_standardReflexiveSimplex (by norm_num) crossVertices
      cross_isUnitBall.isReflexive _ E' cross_counts hE')

end CanonicalLineEhrhartClspanEhrhartSubsetStandardReflexiveSimplex
end MathlibExtTest.Combinatorics
