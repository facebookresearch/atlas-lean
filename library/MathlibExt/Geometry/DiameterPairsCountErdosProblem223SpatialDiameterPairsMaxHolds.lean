/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.DiameterPairsCountErdosProblem223HighDimDiameterPairsAsymptoticHolds
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort
import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Diameter pairs in three-dimensional space (Erdős Problem 223)

This module defines the three-dimensional proposition of Erdős Problem 223 and proves it: for
`n ≥ 4`, the maximum number of pairs at distance `1` among `n` points of `ℝ³` of diameter `1` is
`2n - 2`.

Source: T. F. Bloom, Erdős Problems, Problem #223, https://www.erdosproblems.com/223 (status
SOLVED). UnsolvedMath record UM-30006775 (`EP-223`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The upper bound starts from the approach of K. J. Swanepoel, A new proof of Vázsonyi's conjecture,
J. Combin. Theory Ser. A 115 (2008), 888–892 (not read; unverified).

Counts are of ordered pairs of distinct points at distance `1`, twice the number of pairs, so the
statement reads `2 (2n - 2)`.
-/

namespace MathlibExt.Geometry.DiameterPairsCountErdosProblem223Wanted

@[expose] public section

/-- Erdős Problem 223, `d = 3` (Grünbaum, Heppes, Straszewicz): for `n ≥ 4`, the maximum number of
pairs at distance `1` among `n` points of `ℝ³` of diameter `1` is `2n - 2`. -/
def spatialDiameterPairsMax : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    (∀ A : Finset (EuclideanSpace ℝ (Fin 3)), A.card = n →
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 3))) = 1 → unitPairCount A ≤ 2 * (2 * n - 2)) ∧
    ∃ A : Finset (EuclideanSpace ℝ (Fin 3)), A.card = n ∧
      Metric.diam (A : Set (EuclideanSpace ℝ (Fin 3))) = 1 ∧ unitPairCount A = 2 * (2 * n - 2)

end

open Finset
open scoped RealInnerProductSpace symmDiff

/-! ### The cone of neighbour directions -/

section Cone

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A : Finset V} {x y : V}

/-- The convex cone spanned by the vectors from `x` to the points of `A` at distance `1` from
`x`. -/
private def nbrCone (A : Finset V) (x : V) : PointedCone ℝ V :=
  PointedCone.hull ℝ {u | ∃ y ∈ A, dist x y = 1 ∧ u = y - x}

private lemma sub_mem_nbrCone (hy : y ∈ A) (h : dist x y = 1) : y - x ∈ nbrCone A x :=
  Submodule.subset_span ⟨y, hy, h, rfl⟩

omit [InnerProductSpace ℝ V] in
private lemma norm_sub_eq_one (h : dist x y = 1) : ‖y - x‖ = 1 := by
  rw [← dist_eq_norm, dist_comm, h]

omit [InnerProductSpace ℝ V] in
private lemma ne_of_dist_eq_one (h : dist x y = 1) : y ≠ x := by
  rintro rfl; simp at h

/-- If `q` is within distance `1` of every neighbour of `x`, then it is within distance `1` of
`x + v` for every unit vector `v` of the cone at `x`. This is the homogeneous form. -/
private lemma norm_mul_sq_le {q v : V} (hq : ∀ y ∈ A, dist x y = 1 → dist q y ≤ 1)
    (hv : v ∈ nbrCone A x) : ‖v‖ * ‖q - x‖ ^ 2 ≤ 2 * ⟪q - x, v⟫ := by
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨y, hy, hxy, rfl⟩ := hu
    have h1 : ‖(q - x) - (y - x)‖ ^ 2 ≤ 1 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact pow_le_one₀ dist_nonneg (hq y hy hxy)
    rw [norm_sub_sq_real, norm_sub_eq_one hxy] at h1
    rw [norm_sub_eq_one hxy]
    linarith
  | zero => simp
  | add u w _ _ hu hw =>
    rw [inner_add_right]
    nlinarith [mul_le_mul_of_nonneg_right (norm_add_le u w) (sq_nonneg ‖q - x‖)]
  | smul c u _ hu =>
    rw [show c • u = (c : ℝ) • u from rfl, norm_smul, real_inner_smul_right,
      Real.norm_of_nonneg c.2]
    nlinarith [mul_le_mul_of_nonneg_left hu c.2]

variable (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1)
include hA

/-- A nonzero vector of the cone at `x` has a positive inner product with `x' - x` for every other
point `x'` of `A`. -/
private lemma inner_pos_of_mem {x' v : V} (hx' : x' ∈ A) (hne : x' ≠ x) (hv : v ∈ nbrCone A x)
    (hv0 : v ≠ 0) : 0 < ⟪x' - x, v⟫ := by
  have h := norm_mul_sq_le (fun y hy _ => hA x' hx' y hy) hv
  have h1 := norm_pos_iff.mpr hv0
  have h2 := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h3 : 0 < ‖v‖ * ‖x' - x‖ ^ 2 := by positivity
  linarith

/-- If `v` is a unit vector of the cone at `x` and `w` a unit vector of the opposite of the cone at
`y`, then `‖v + w - (y - x)‖ ≤ 1`. This is the homogeneous form. -/
private lemma inner_add_mul_le {v w : V} (hv : v ∈ nbrCone A x) (hw : -w ∈ nbrCone A y) :
    2 * ⟪v, w⟫ + (1 + ‖y - x‖ ^ 2) * (‖v‖ * ‖w‖) ≤
      2 * (‖w‖ * ⟪v, y - x⟫ + ‖v‖ * ⟪w, y - x⟫) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hn := norm_pos_iff.mpr hv0
  have hu1 : ‖(‖v‖⁻¹ • v)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hv' : v = ‖v‖ • ‖v‖⁻¹ • v := (smul_inv_smul₀ hn.ne' v).symm
  have hu := (nbrCone A x).smul_mem (inv_nonneg.mpr hn.le) hv
  generalize ‖v‖⁻¹ • v = u at hu1 hv' hu
  have h1 : ∀ z ∈ A, dist y z = 1 → dist (x + u) z ≤ 1 := by
    intro z hz _
    have h := norm_mul_sq_le (fun y hy _ => hA z hz y hy) hu
    rw [hu1, one_mul] at h
    rw [dist_comm, dist_eq_norm, ← sub_sub]
    refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
    rw [norm_sub_sq_real, hu1]
    linarith
  have h := mul_le_mul_of_nonneg_left (norm_mul_sq_le h1 hw) hn.le
  rw [show x + u - y = u - (y - x) by abel, norm_sub_sq_real, hu1, norm_neg, inner_neg_right,
    inner_sub_left, real_inner_comm w (y - x)] at h
  rw [hv', real_inner_smul_left, real_inner_smul_left, ← hv']
  linarith

/-- The cone at `x` meets the opposite of the cone at `y` at most in the ray through `y - x`, and
only if `x` and `y` are at distance `1`. -/
private lemma eq_smul_of_mem_of_neg_mem {v : V} (hx : x ∈ A) (hy : y ∈ A) (hv : v ∈ nbrCone A x)
    (hw : -v ∈ nbrCone A y) (hv0 : v ≠ 0) : dist x y = 1 ∧ v = ‖v‖ • (y - x) := by
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have h := inner_add_mul_le hA hv hw
  have hd : ‖y - x‖ ≤ 1 := by rw [← dist_eq_norm]; exact hA y hy x hx
  have h1 := real_inner_le_norm v (y - x)
  rw [real_inner_self_eq_norm_sq] at h
  have h2 : (3 + ‖y - x‖ ^ 2) * ‖v‖ ≤ 4 * ⟪v, y - x⟫ :=
    le_of_mul_le_mul_left (by linarith) hn
  have h3 : ‖y - x‖ = 1 := by
    have h4 : 0 ≤ 4 * ‖y - x‖ - 3 - ‖y - x‖ ^ 2 :=
      nonneg_of_mul_nonneg_right (by linarith) hn
    nlinarith [norm_nonneg (y - x)]
  have h4 := (inner_eq_norm_mul_iff_real (x := v) (y := y - x)).mp (by
    rw [h3] at h1 h2 ⊢; linarith)
  exact ⟨by rw [dist_comm, dist_eq_norm, h3], by rwa [h3, one_smul] at h4⟩

/-- The inner product of the components of `a` and `b` orthogonal to a unit vector `d`. -/
private def perp (d a b : V) : ℝ := ⟪a, b⟫ - ⟪a, d⟫ * ⟪b, d⟫

/-- If `x` and `y` are at distance `1`, then a vector of the cone at `x` and a vector of the
opposite of the cone at `y`, neither a multiple of `y - x`, make an obtuse angle in the projection
along `y - x`. -/
private lemma perp_neg {a b : V} (hxy : dist x y = 1) (ha : a ∈ nbrCone A x)
    (hb : -b ∈ nbrCone A y) (ha' : ∀ c : ℝ, a ≠ c • (y - x)) (hb' : ∀ c : ℝ, b ≠ c • (y - x)) :
    perp (y - x) a b < 0 := by
  have hd := norm_sub_eq_one hxy
  have key : ∀ {c : V}, (∀ r : ℝ, c ≠ r • (y - x)) → ⟪c, y - x⟫ < ‖c‖ := fun {c} hc => by
    have h := inner_lt_norm_mul_iff_real (x := c) (y := y - x)
    rw [hd, mul_one, one_smul] at h
    exact h.mpr (hc _)
  have h := inner_add_mul_le hA ha hb
  rw [hd] at h
  unfold perp
  nlinarith [mul_pos (sub_pos.mpr (key ha')) (sub_pos.mpr (key hb'))]

/-- Let `x` and `y` be at distance `1`, and let the opposite of the cone at `y` contain a vector `b`
that is no multiple of `y - x`. If a combination `s • a₁ + t • a₂`, with `s > 0` and `t ≥ 0`, of
vectors of the cone at `x` is a multiple of `y - x`, then so is `a₁`. -/
private lemma false_of_combination {a₁ a₂ b : V} {s t c : ℝ} (hxy : dist x y = 1)
    (h₁ : a₁ ∈ nbrCone A x) (h₂ : a₂ ∈ nbrCone A x) (hb : -b ∈ nbrCone A y)
    (h₁' : ∀ c : ℝ, a₁ ≠ c • (y - x)) (hb' : ∀ c : ℝ, b ≠ c • (y - x)) (hs : 0 < s) (ht : 0 ≤ t)
    (h : s • a₁ + t • a₂ = c • (y - x)) : False := by
  have solve : ∀ r : ℝ, t • a₂ ≠ r • (y - x) := by
    intro r hr
    refine h₁' (s⁻¹ * (c - r)) ?_
    rw [mul_smul, eq_inv_smul_iff₀ hs.ne', sub_smul, ← h, hr, add_sub_cancel_right]
  have ht0 : 0 < t := lt_of_le_of_ne ht fun h0 => solve 0 (by rw [← h0]; simp)
  have h3 := perp_neg hA hxy h₁ hb h₁' hb'
  have h4 := perp_neg hA hxy h₂ hb (fun r hr => solve (t * r) (by rw [hr, smul_smul])) hb'
  have h5 : perp (y - x) (s • a₁ + t • a₂) b = 0 := by
    rw [h]
    simp only [perp, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_sub_eq_one hxy]
    rw [real_inner_comm b]; ring
  have h6 : perp (y - x) (s • a₁ + t • a₂) b =
      s * perp (y - x) a₁ b + t * perp (y - x) a₂ b := by
    simp only [perp, inner_add_left, real_inner_smul_left]; ring
  nlinarith

/-- The directions from `x` to two different neighbours are not proportional. -/
private lemma sub_ne_smul_sub {y' : V} (hy : y ∈ A) (hy' : y' ∈ A) (h : dist x y = 1)
    (h' : dist x y' = 1) (hne : y' ≠ y) (c : ℝ) : y' - x ≠ c • (y - x) := by
  intro hc
  have hd' := norm_sub_eq_one h'
  have h1 := inner_pos_of_mem hA hy (ne_of_dist_eq_one h) (sub_mem_nbrCone hy' h')
    (by intro h0; simp [h0] at hd')
  rw [hc, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_sub_eq_one h] at h1
  rw [hc, norm_smul, norm_sub_eq_one h, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)] at hd'
  rw [hd', one_smul] at hc
  exact hne (sub_left_injective hc)

/-- The cone at `x` contains no line. -/
private lemma eq_zero_of_mem_of_neg_mem {v : V} (hx : x ∈ A) (hv : v ∈ nbrCone A x)
    (hv' : -v ∈ nbrCone A x) : v = 0 := by
  by_contra h0
  exact ne_of_dist_eq_one (eq_smul_of_mem_of_neg_mem hA hx hx hv hv' h0).1 rfl

/-- Every point of `A` that has a neighbour has a second one. -/
private def TwoNbrs (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ∃ z ∈ A, dist x z = 1 ∧ z ≠ y

variable (h2 : TwoNbrs A)
include h2

/-- If `x` and `y` are at distance `1`, then the opposite of the cone at `y` contains a vector that
is no multiple of `y - x`. -/
private lemma exists_second_direction (hx : x ∈ A) (hy : y ∈ A) (d : dist x y = 1) :
    ∃ b, -b ∈ nbrCone A y ∧ ∀ c : ℝ, b ≠ c • (y - x) := by
  obtain ⟨z, hz, dz, hzx⟩ := h2 y hy x hx (by rw [dist_comm, d])
  refine ⟨y - z, by rw [neg_sub]; exact sub_mem_nbrCone hz dz, fun r hr => ?_⟩
  refine sub_ne_smul_sub hA hx hz (by rw [dist_comm, d]) dz hzx r ?_
  rw [← neg_sub y z, hr, ← smul_neg, neg_sub]

/-- On the lines parallel to `N`, the cone at `x` cannot have a point above the opposite of the cone
at `y` in one place and a point below it in another, unless `N` is an edge direction. -/
private lemma false_of_crossing {N v v' w w' : V} {s t : ℝ} (hx : x ∈ A) (hy : y ∈ A)
    (hN : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ∀ c : ℝ, N ≠ c • (y - x)) (hv : v ∈ nbrCone A x)
    (hw : w ∈ nbrCone A x) (hv' : -v' ∈ nbrCone A y) (hw' : -w' ∈ nbrCone A y) (hv0 : v ≠ 0)
    (hs : 0 < s) (ht : 0 < t) (e₁ : v - v' = t • N) (e₂ : w' - w = s • N) : False := by
  have ez : s • v + t • w = s • v' + t • w' := by
    rw [show v = v' + t • N by rw [← e₁]; abel, show w' = w + s • N by rw [← e₂]; abel]
    module
  have hsv := (nbrCone A x).smul_mem hs.le hv
  have htw := (nbrCone A x).smul_mem ht.le hw
  obtain ⟨hxy, hz⟩ := eq_smul_of_mem_of_neg_mem hA hx hy (add_mem hsv htw)
    (by
      rw [ez, neg_add, ← smul_neg, ← smul_neg]
      exact add_mem ((nbrCone A y).smul_mem hs.le hv') ((nbrCone A y).smul_mem ht.le hw'))
    fun h0 => (smul_ne_zero hs.ne' hv0) (eq_zero_of_mem_of_neg_mem hA hx hsv
      (by rwa [neg_eq_of_add_eq_zero_right h0]))
  have mirror : ∀ a ∈ nbrCone A x, (∀ c : ℝ, a ≠ c • (y - x)) → (∀ c : ℝ, v' ≠ c • (y - x)) →
      False := by
    intro a ha ha' hv1
    refine false_of_combination (x := y) (y := x) (a₁ := -v') (a₂ := -w') (b := -a) (s := s)
      (t := t) (c := ‖s • v + t • w‖) hA (by rw [dist_comm, hxy]) hv' hw' (by rwa [neg_neg])
      (fun c hc => hv1 c ?_) (fun c hc => ha' c ?_) hs ht.le ?_
    · rw [← neg_neg v', hc, ← smul_neg, neg_sub]
    · rw [← neg_neg a, hc, ← smul_neg, neg_sub]
    · rw [smul_neg, smul_neg, ← neg_add, ← ez, hz, ← smul_neg, neg_sub, ← hz]
  by_cases h : ∀ c : ℝ, v ≠ c • (y - x)
  · by_cases h' : ∀ c : ℝ, v' ≠ c • (y - x)
    · exact mirror v hv h h'
    · obtain ⟨b, hb, hb'⟩ := exists_second_direction hA h2 hx hy hxy
      exact false_of_combination hA hxy hv hw hb h hb' hs ht.le hz
  · push Not at h
    obtain ⟨c, hc⟩ := h
    obtain ⟨z, hz1, dz, hzy⟩ := h2 x hx y hy hxy
    refine mirror (z - x) (sub_mem_nbrCone hz1 dz) (sub_ne_smul_sub hA hy hz1 hxy dz hzy) ?_
    intro r hr
    refine hN x hx y hy hxy (t⁻¹ * (c - r)) ?_
    rw [mul_smul, eq_inv_smul_iff₀ ht.ne', sub_smul, ← hc, ← hr, e₁]

/-- In a set of diameter at most one satisfying `TwoNbrs`, three distinct unit neighbour directions
at a point are linearly independent. -/
private lemma linearIndependent_nbrs (hx : x ∈ A) {y : Fin 3 → V} (hy : Function.Injective y)
    (hyA : ∀ i, y i ∈ A ∧ dist x (y i) = 1) : LinearIndependent ℝ fun i => y i - x := by
  have dep : ∀ i j k : Fin 3, i ≠ k → ∀ s t c : ℝ,
      s • (y i - x) + t • (y j - x) + c • (y k - x) = 0 → 0 ≤ s * t → s = 0 := by
    intro i j k hik s t c h hst
    obtain ⟨b, hb, hb'⟩ := exists_second_direction hA h2 hx (hyA k).1 (hyA k).2
    have key : ∀ s t c : ℝ, 0 < s → 0 ≤ t →
        s • (y i - x) + t • (y j - x) + c • (y k - x) = 0 → False := fun s t c hs ht h =>
      false_of_combination hA (hyA k).2 (sub_mem_nbrCone (hyA i).1 (hyA i).2)
        (sub_mem_nbrCone (hyA j).1 (hyA j).2) hb
        (sub_ne_smul_sub hA (hyA k).1 (hyA i).1 (hyA k).2 (hyA i).2 (hy.ne hik)) hb' hs ht
        (c := -c) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
    rcases lt_trichotomy s 0 with hs | hs | hs
    · refine (key (-s) (-t) (-c) (neg_pos.mpr hs) (neg_nonneg.mpr ?_) ?_).elim
      · exact nonpos_of_mul_nonneg_right hst hs
      · rw [neg_smul, neg_smul, neg_smul, ← neg_add, ← neg_add, h, neg_zero]
    · exact hs
    · exact (key s t c hs (nonneg_of_mul_nonneg_right hst hs) h).elim
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  have a01 := dep 0 1 2 (by decide) (g 0) (g 1) (g 2) hg
  have a10 := dep 1 0 2 (by decide) (g 1) (g 0) (g 2) (by rw [← hg]; abel)
  have a02 := dep 0 2 1 (by decide) (g 0) (g 2) (g 1) (by rw [← hg]; abel)
  have a20 := dep 2 0 1 (by decide) (g 2) (g 0) (g 1) (by rw [← hg]; abel)
  have a12 := dep 1 2 0 (by decide) (g 1) (g 2) (g 0) (by rw [← hg]; abel)
  have a21 := dep 2 1 0 (by decide) (g 2) (g 1) (g 0) (by rw [← hg]; abel)
  have h3 : 0 ≤ g 0 * g 1 ∨ 0 ≤ g 0 * g 2 ∨ 0 ≤ g 1 * g 2 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b1, b2, b3⟩ := hcon
    nlinarith [mul_pos_of_neg_of_neg b1 b2,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (g 0)) b3.le]
  have key : g 0 = 0 ∧ g 1 = 0 ∧ g 2 = 0 := by
    rcases h3 with h3 | h3 | h3
    · have b := a01 h3
      exact ⟨b, a10 (by rw [b, mul_zero]), a20 (by rw [b, mul_zero])⟩
    · have b := a02 h3
      exact ⟨b, a10 (by rw [b, mul_zero]), a20 (by rw [b, mul_zero])⟩
    · have b := a12 h3
      exact ⟨a01 (by rw [b, mul_zero]), b, a21 (by rw [b, mul_zero])⟩
  intro i
  fin_cases i
  exacts [key.1, key.2.1, key.2.2]

end Cone

/-! ### Counting along a cyclic sweep -/

section Sweep

variable {I : Type*}

/-- The relation `r` is a strict total order on the finite set `S`. -/
private structure StrictTotalOn (r : I → I → Prop) (S : Finset I) : Prop where
  asymm : ∀ a ∈ S, ∀ b ∈ S, r a b → ¬ r b a
  total : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a
  trans : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, r a b → r b c → r a c

private lemma StrictTotalOn.mono {r : I → I → Prop} {S T : Finset I} (h : StrictTotalOn r T)
    (hST : S ⊆ T) : StrictTotalOn r S :=
  ⟨fun a ha b hb => h.asymm a (hST ha) b (hST hb), fun a ha b hb => h.total a (hST ha) b (hST hb),
    fun a ha b hb c hc => h.trans a (hST ha) b (hST hb) c (hST hc)⟩

variable {r : I → I → Prop} {col : I → Bool}

open Classical in
/-- The pairs `(a, b)` of elements of `S` of different colours such that `b` comes next after `a`
in the order `r` on `S`. -/
private noncomputable def bichromatic (r : I → I → Prop) (col : I → Bool) (S : Finset I) :
    Finset (I × I) :=
  (S ×ˢ S).filter fun p => col p.1 ≠ col p.2 ∧ r p.1 p.2 ∧ ∀ c ∈ S, r p.1 c → ¬ r c p.2

private lemma mem_bichromatic {S : Finset I} {p : I × I} : p ∈ bichromatic r col S ↔
    (p.1 ∈ S ∧ p.2 ∈ S) ∧ col p.1 ≠ col p.2 ∧ r p.1 p.2 ∧ ∀ c ∈ S, r p.1 c → ¬ r c p.2 := by
  simp [bichromatic, and_assoc]

variable [DecidableEq I]

/-- Inserting an element changes at most two bichromatic consecutive pairs. -/
private lemma card_symmDiff_insert_le {S : Finset I} {c : I} (hc : c ∉ S)
    (h : StrictTotalOn r (insert c S)) :
    (bichromatic r col (insert c S) ∆ bichromatic r col S).card ≤ 2 := by
  let Up (a : I) : Prop := a ∈ S ∧ r a c ∧ ∀ d ∈ S, r a d → ¬ r d c
  let Dn (b : I) : Prop := b ∈ S ∧ r c b ∧ ∀ d ∈ S, r c d → ¬ r d b
  have mc : c ∈ insert c S := mem_insert_self _ _
  have ms : ∀ {a}, a ∈ S → a ∈ insert c S := fun h => mem_insert_of_mem h
  have hUp : ∀ a b, Up a → Up b → a = b := by
    intro a b ha hb
    by_contra hab
    rcases h.total a (ms ha.1) b (ms hb.1) hab with h1 | h1
    · exact ha.2.2 b hb.1 h1 hb.2.1
    · exact hb.2.2 a ha.1 h1 ha.2.1
  have hDn : ∀ a b, Dn a → Dn b → a = b := by
    intro a b ha hb
    by_contra hab
    rcases h.total a (ms ha.1) b (ms hb.1) hab with h1 | h1
    · exact hb.2.2 a ha.1 ha.2.1 h1
    · exact ha.2.2 b hb.1 hb.2.1 h1
  -- a changed pair is `(a, c)`, `(c, b)` or `(a, b)`, with `a` just before and `b` just after `c`
  let g (p : I × I) : Fin 3 := if p.2 = c then 0 else if p.1 = c then 1 else 2
  have ne : ∀ {a}, a ∈ S → a ≠ c := fun ha h => hc (h ▸ ha)
  have key : ∀ p ∈ bichromatic r col (insert c S) ∆ bichromatic r col S, col p.1 ≠ col p.2 ∧
      ((g p = 0 ∧ p.2 = c ∧ Up p.1) ∨ (g p = 1 ∧ p.1 = c ∧ Dn p.2) ∨
        (g p = 2 ∧ Up p.1 ∧ Dn p.2)) := by
    rintro ⟨a, b⟩ hp
    rw [mem_symmDiff, mem_bichromatic, mem_bichromatic] at hp
    dsimp only at hp ⊢
    rcases hp with ⟨⟨⟨ha, hb⟩, hcol, hab, hbet⟩, hn⟩ | ⟨⟨⟨ha, hb⟩, hcol, hab, hbet⟩, hn⟩
    · refine ⟨hcol, ?_⟩
      rcases mem_insert.mp hb with rfl | hb'
      · refine Or.inl ⟨by simp [g], rfl, ?_, hab, fun d hd => hbet d (ms hd)⟩
        exact mem_of_mem_insert_of_ne ha fun h => hcol (by rw [h])
      · rcases mem_insert.mp ha with rfl | ha'
        · exact Or.inr (Or.inl ⟨by simp [g, ne hb'], rfl, hb', hab, fun d hd => hbet d (ms hd)⟩)
        · exact absurd ⟨⟨ha', hb'⟩, hcol, hab, fun d hd => hbet d (ms hd)⟩ hn
    · have h3 : r a c ∧ r c b := by
        by_contra hcon
        refine hn ⟨⟨ms ha, ms hb⟩, hcol, hab, fun d hd h1 h2 => ?_⟩
        rcases mem_insert.mp hd with rfl | hd'
        · exact hcon ⟨h1, h2⟩
        · exact hbet d hd' h1 h2
      refine ⟨hcol, Or.inr (Or.inr ⟨by simp [g, ne ha, ne hb], ⟨ha, h3.1, fun d hd h1 h2 => ?_⟩,
        ⟨hb, h3.2, fun d hd h1 h2 => ?_⟩⟩)⟩
      · exact hbet d hd h1 (h.trans d (ms hd) c mc b (ms hb) h2 h3.2)
      · exact hbet d hd (h.trans a (ms ha) c mc d (ms hd) h3.1 h1) h2
  have hinj : Set.InjOn g (bichromatic r col (insert c S) ∆ bichromatic r col S : Finset _) := by
    intro p hp q hq hpq
    rcases (key p hp).2 with h1 | h1 | h1 <;> rcases (key q hq).2 with h2 | h2 | h2 <;>
      rw [h1.1, h2.1] at hpq <;> try exact absurd hpq (by decide)
    · exact Prod.ext (hUp _ _ h1.2.2 h2.2.2) (h1.2.1.trans h2.2.1.symm)
    · exact Prod.ext (h1.2.1.trans h2.2.1.symm) (hDn _ _ h1.2.2 h2.2.2)
    · exact Prod.ext (hUp _ _ h1.2.1 h2.2.1) (hDn _ _ h1.2.2 h2.2.2)
  by_contra hcard
  rw [← card_image_of_injOn hinj, not_le] at hcard
  have huniv := eq_univ_of_card _ (le_antisymm (card_le_univ _)
    (by rw [Fintype.card_fin]; exact hcard))
  have get : ∀ k : Fin 3, ∃ p ∈ bichromatic r col (insert c S) ∆ bichromatic r col S, g p = k :=
    fun k => mem_image.mp (huniv ▸ mem_univ k)
  obtain ⟨p, hp, gp⟩ := get 0
  obtain ⟨q, hq, gq⟩ := get 1
  obtain ⟨t, ht, gt⟩ := get 2
  obtain ⟨cp, h1⟩ := key p hp
  obtain ⟨cq, h2⟩ := key q hq
  obtain ⟨ct, h3⟩ := key t ht
  simp only [gp, gq, gt, zero_ne_one, one_ne_zero, Fin.reduceEq, false_and, true_and, false_or,
    or_false] at h1 h2 h3
  rw [h1.1] at cp
  rw [h2.1] at cq
  rw [hUp _ _ h3.1 h1.2, hDn _ _ h3.2 h2.2] at ct
  -- three elements cannot have pairwise different colours
  revert cp cq ct
  generalize col p.1 = x, col c = y, col q.2 = z
  decide +revert

/-- Removing the elements of `T \ S` from `T` changes at most `2 |T \ S|` bichromatic consecutive
pairs. -/
private lemma card_symmDiff_le {S T : Finset I} (hST : S ⊆ T) (h : StrictTotalOn r T) :
    (bichromatic r col T ∆ bichromatic r col S).card ≤ 2 * (T \ S).card := by
  induction hn : (T \ S).card generalizing T with
  | zero =>
    rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hn
    simp [hn.antisymm hST]
  | succ n ih =>
    obtain ⟨c, hc⟩ : (T \ S).Nonempty := card_pos.mp (by omega)
    obtain ⟨hcT, hcS⟩ := mem_sdiff.mp hc
    have hT : insert c (T.erase c) = T := insert_erase hcT
    have h1 := card_symmDiff_insert_le (col := col) (notMem_erase c T) (by rwa [hT])
    rw [hT] at h1
    have h2 := ih (T := T.erase c) (subset_erase.mpr ⟨hST, hcS⟩) (h.mono (erase_subset _ _))
      (by rw [erase_sdiff_comm, card_erase_of_mem hc, hn, Nat.add_sub_cancel])
    refine (card_le_card (symmDiff_triangle _ (bichromatic r col (T.erase c)) _)).trans ?_
    exact (card_union_le _ _).trans (by omega)

section Cyclic

variable {m : ℕ}

open Fin.NatCast in
/-- A property that holds at one place of a cyclic list and fails at another is lost at some
step. -/
private lemma exists_exit {P : Fin (m + 1) → Prop} {i j : Fin (m + 1)} (hi : P i) (hj : ¬ P j) :
    ∃ k, P k ∧ ¬ P (k + 1) := by
  by_contra h
  push Not at h
  have h1 : ∀ n : ℕ, P (i + (n : Fin (m + 1))) := by
    intro n
    induction n with
    | zero => simpa using hi
    | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact h _ ih
  have h2 := h1 (j - i).val
  rw [Fin.cast_val_eq_self, add_sub_cancel] at h2
  exact hj h2

/-- A property that holds at some places of a cyclic list and fails at others changes at least
twice. -/
private lemma two_le_card_changes {P : Fin (m + 1) → Prop} [DecidablePred P] {i j : Fin (m + 1)}
    (hi : P i) (hj : ¬ P j) :
    2 ≤ (univ.filter fun k => (P k ∧ ¬ P (k + 1)) ∨ (¬ P k ∧ P (k + 1))).card := by
  obtain ⟨k, hk⟩ := exists_exit hi hj
  obtain ⟨l, hl⟩ := exists_exit (P := fun k => ¬ P k) hj (not_not.mpr hi)
  have hkl : k ≠ l := by rintro rfl; exact hl.1 hk.1
  rw [← card_pair hkl]
  refine card_le_card fun x hx => ?_
  rcases mem_insert.mp hx with rfl | hx
  · simp [hk]
  · rw [mem_singleton.mp hx]; simp [hl.1, not_not.mp hl.2]

end Cyclic

open Classical in
/-- Let `act 0, …, act m` be the sets of regions met by a sweep that returns to its start, each
totally ordered by `r`, and suppose that each region outside `T` is always met and each region of
`T` is left at most once. If every pair of `J` is a bichromatic consecutive pair at some place but
not everywhere, then `J` has at most `2 |T|` elements. -/
private theorem card_le_two_mul_of_sweep {m : ℕ} (act : Fin (m + 1) → Finset I) {U : Finset I}
    (hU : ∀ i, act i ⊆ U) (hr : ∀ i, StrictTotalOn r (act i)) (J : Finset (I × I))
    (hJ : ∀ p ∈ J, ∃ i, p ∈ bichromatic r col (act i))
    (hJ' : ∀ p ∈ J, ∃ i, p ∉ bichromatic r col (act i)) (T : Finset I)
    (hT : ∀ c ∈ U, c ∉ T → ∀ i, c ∈ act i)
    (hex : ∀ c ∈ T, (univ.filter fun i => c ∈ act i ∧ c ∉ act (i + 1)).card ≤ 1) :
    J.card ≤ 2 * T.card := by
  let D (i : Fin (m + 1)) := bichromatic r col (act i) ∆ bichromatic r col (act (i + 1))
  have h1 : 2 * J.card ≤ ∑ i, (D i).card := by
    calc 2 * J.card = ∑ _p ∈ J, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ J, (univ.filter fun i => p ∈ D i).card := sum_le_sum fun p hp => by
          obtain ⟨i, hi⟩ := hJ p hp
          obtain ⟨j, hj⟩ := hJ' p hp
          refine (two_le_card_changes (P := fun i => p ∈ bichromatic r col (act i)) hi hj).trans
            (le_of_eq (congrArg card ?_))
          ext k
          simp only [D, mem_filter, mem_univ, true_and, mem_symmDiff]
          tauto
      _ = ∑ i, (J.filter fun p => p ∈ D i).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun p i => p ∈ D i
      _ ≤ _ := sum_le_sum fun i _ => card_le_card fun p hp => (mem_filter.mp hp).2
  have h2 : ∀ i, (D i).card ≤ 2 * (act i \ act (i + 1)).card + 2 * (act (i + 1) \ act i).card := by
    intro i
    have a1 := card_symmDiff_le (col := col) (inter_subset_left (s₂ := act (i + 1))) (hr i)
    have a2 := card_symmDiff_le (col := col) (inter_subset_right (s₁ := act i)) (hr (i + 1))
    rw [sdiff_inter_self_left] at a1
    rw [sdiff_inter_self_right, symmDiff_comm] at a2
    refine (card_le_card (symmDiff_triangle _ (bichromatic r col (act i ∩ act (i + 1))) _)).trans ?_
    exact (card_union_le _ _).trans (by omega)
  have h3 : ∑ i, (act i \ act (i + 1)).card ≤ T.card := by
    calc ∑ i, (act i \ act (i + 1)).card
        = ∑ i, (U.bipartiteAbove (fun i c => c ∈ act i ∧ c ∉ act (i + 1)) i).card :=
          sum_congr rfl fun i _ => congrArg card (by
            ext c
            simp only [bipartiteAbove, mem_filter, mem_sdiff]
            exact ⟨fun h => ⟨hU i h.1, h⟩, fun h => h.2⟩)
      _ = ∑ c ∈ U, (univ.filter fun i => c ∈ act i ∧ c ∉ act (i + 1)).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ c ∈ U, if c ∈ T then 1 else 0 := by
          refine sum_le_sum fun c hc => ?_
          split_ifs with h
          · exact hex c h
          · simp [hT c hc h]
      _ ≤ T.card := by
          rw [sum_ite_mem, sum_const, smul_eq_mul, mul_one]
          exact card_le_card inter_subset_right
  have h4 : ∑ i, (act (i + 1) \ act i).card = ∑ i, (act i \ act (i + 1)).card := by
    have e : ∀ i, (act i).card + (act (i + 1) \ act i).card =
        (act (i + 1)).card + (act i \ act (i + 1)).card := fun i => by
      have e1 := card_sdiff_add_card (act i) (act (i + 1))
      have e2 := card_sdiff_add_card (act (i + 1)) (act i)
      rw [union_comm] at e2
      omega
    have e1 := sum_congr (rfl : (univ : Finset (Fin (m + 1))) = univ) fun i _ => e i
    have e2 : ∑ i, (act (i + 1)).card = ∑ i, (act i).card :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin (m + 1))) fun i => (act i).card
    rw [sum_add_distrib, sum_add_distrib] at e1
    omega
  have h5 := h1.trans (sum_le_sum fun i _ => h2 i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h5
  omega

end Sweep

local notation "E³" => EuclideanSpace ℝ (Fin 3)

/-! ### Directions around an axis -/

section Directions

/-- The determinant of three vectors of `ℝ³`. -/
private def det3 (a b c : E³) : ℝ := (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det

private lemma det3_eq (a b c : E³) : det3 a b c =
    a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
      a 2 * (b 0 * c 1 - b 1 * c 0) := by
  simp only [det3, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val]
  ring

/-- Cramer's rule for `v` with respect to `N`, `u` and `w`. -/
private lemma det3_smul_eq (N u w v : E³) :
    det3 N u w • v = det3 v u w • N + det3 N v w • u + det3 N u v • w := by
  ext i
  fin_cases i <;> simp [det3_eq] <;> ring

private lemma det3_mul_det3 (N a b u v : E³) :
    det3 N a u * det3 N b v - det3 N b u * det3 N a v = det3 N a b * det3 N u v := by
  simp only [det3_eq]; ring

private lemma det3_swap (N u v : E³) : det3 N v u = -det3 N u v := by
  simp only [det3_eq]; ring

private lemma exists_det3_ne_zero {a b : E³} (hb : b ≠ 0) (h : ∀ c : ℝ, a ≠ c • b) :
    ∃ v, det3 v a b ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have h0 := hcon (EuclideanSpace.single 0 1)
  have h1 := hcon (EuclideanSpace.single 1 1)
  have h2 := hcon (EuclideanSpace.single 2 1)
  simp [det3_eq] at h0 h1 h2
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
    by_contra hb'
    push Not at hb'
    exact hb (by ext i; simpa using hb' i)
  refine h (a i / b i) ?_
  ext j
  rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

private lemma exists_combination {u : Fin 3 → E³} (hu : LinearIndependent ℝ u) (v : E³) :
    ∃ c : Fin 3 → ℝ, v = ∑ i, c i • u i := by
  let b := basisOfLinearIndependentOfCardEqFinrank hu (by simp)
  exact ⟨b.repr v, by simpa [b] using (b.sum_repr v).symm⟩

private lemma det3_sum (c : Fin 3 → ℝ) (u : Fin 3 → E³) (a b : E³) :
    det3 (∑ i, c i • u i) a b = ∑ i, c i * det3 (u i) a b := by
  simp only [det3_eq, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

open Polynomial in
/-- Some combination of a basis with positive coefficients avoids finitely many given planes
through the origin. -/
private lemma exists_generic {u : Fin 3 → E³} (hu : LinearIndependent ℝ u) (P : Finset (E³ × E³))
    (hP : ∀ p ∈ P, p.2 ≠ 0 ∧ ∀ c : ℝ, p.1 ≠ c • p.2) :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧ ∀ p ∈ P, det3 (∑ i, a i • u i) p.1 p.2 ≠ 0 := by
  let q (p : E³ × E³) : ℝ[X] := ∑ i : Fin 3, C (det3 (u i) p.1 p.2) * X ^ (i : ℕ)
  have hq : ∀ p ∈ P, q p ≠ 0 := by
    intro p hp h0
    obtain ⟨v, hv⟩ := exists_det3_ne_zero (hP p hp).1 (hP p hp).2
    obtain ⟨c, rfl⟩ := exists_combination hu v
    refine hv ?_
    rw [det3_sum]
    refine sum_eq_zero fun i _ => ?_
    have h1 := congrArg (fun r : ℝ[X] => r.coeff (i : ℕ)) h0
    simp only [q, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero, Fin.val_inj, mul_ite,
      mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at h1
    rw [h1, mul_zero]
  obtain ⟨ε, hε, hroot⟩ : ∃ ε : ℝ, 0 < ε ∧ ¬ (∏ p ∈ P, q p).IsRoot ε := by
    by_contra hcon
    push Not at hcon
    exact prod_ne_zero_iff.mpr hq
      (eq_zero_of_infinite_isRoot _ ((Set.Ioi_infinite (0 : ℝ)).mono fun x hx => hcon x hx))
  refine ⟨fun i => ε ^ (i : ℕ), fun i => pow_pos hε _, fun p hp h0 => hroot ?_⟩
  rw [IsRoot, eval_prod]
  refine prod_eq_zero hp ?_
  rw [← h0, det3_sum]
  simp only [q, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  exact sum_congr rfl fun i _ => mul_comm _ _

/-- Finitely many vectors `(p i, q i)` of the plane on different rays can be listed so that, if
the turn from one to another is less than a half-turn, then the vector listed next after the first
lies between the two. -/
private lemma exists_cyclic_order {ι : Type*} (D : Finset ι) (hD : D.Nonempty) (p q : ι → ℝ)
    (hpq : ∀ i ∈ D, p i ≠ 0 ∨ q i ≠ 0)
    (hray : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → p i * q j - q i * p j = 0 → p i * p j + q i * q j < 0) :
    ∃ (m : ℕ) (f : Fin (m + 1) → ι), Function.Injective f ∧ (∀ d, d ∈ D ↔ ∃ i, f i = d) ∧
      ∀ i j, 0 < p (f i) * q (f j) - q (f i) * p (f j) →
        0 ≤ p (f i) * q (f (i + 1)) - q (f i) * p (f (i + 1)) ∧
        0 ≤ p (f (i + 1)) * q (f j) - q (f (i + 1)) * p (f j) := by
  classical
  let z (i : ι) : ℂ := ⟨p i, q i⟩
  let θ (i : ι) : ℝ := (z i).arg
  have hz : ∀ i ∈ D, 0 < ‖z i‖ := fun i hi => norm_pos_iff.mpr fun h =>
    (hpq i hi).elim (fun h1 => h1 (congrArg Complex.re h)) fun h1 => h1 (congrArg Complex.im h)
  have hp : ∀ i, p i = ‖z i‖ * Real.cos (θ i) := fun i => (Complex.norm_mul_cos_arg (z i)).symm
  have hq : ∀ i, q i = ‖z i‖ * Real.sin (θ i) := fun i => (Complex.norm_mul_sin_arg (z i)).symm
  have cross : ∀ i j, p i * q j - q i * p j = ‖z i‖ * ‖z j‖ * Real.sin (θ j - θ i) := by
    intro i j
    rw [Real.sin_sub, hp i, hp j, hq i, hq j]; ring
  have hinj : Set.InjOn θ D := by
    intro i hi j hj hij
    by_contra hne
    have h1 := hray i hi j hj hne (by rw [cross, hij, sub_self, Real.sin_zero, mul_zero])
    rw [hp i, hp j, hq i, hq j, hij] at h1
    nlinarith [mul_pos (hz i hi) (hz j hj), Real.sin_sq_add_cos_sq (θ j)]
  obtain ⟨m, hm⟩ : ∃ m, D.card = m + 1 := ⟨D.card - 1, by have := hD.card_pos; omega⟩
  let g := (D.image θ).orderEmbOfFin (by rw [card_image_of_injOn hinj, hm])
  have hg : ∀ i, ∃ d ∈ D, θ d = g i := fun i => mem_image.mp (orderEmbOfFin_mem _ _ i)
  choose f hfD hfg using hg
  have mono : ∀ i j, i ≤ j → θ (f i) ≤ θ (f j) := fun i j h => by
    rw [hfg, hfg]; exact g.monotone h
  refine ⟨m, f, fun i j h => g.injective (by rw [← hfg, ← hfg, h]), fun d => ⟨fun hd => ?_, ?_⟩, ?_⟩
  · obtain ⟨i, hi⟩ : θ d ∈ Set.range g := by
      rw [range_orderEmbOfFin]; exact mem_coe.mpr (mem_image_of_mem _ hd)
    exact ⟨i, hinj (hfD i) hd (by rw [hfg, hi])⟩
  · rintro ⟨i, rfl⟩; exact hfD i
  intro i j h
  rw [cross] at h ⊢
  rw [cross]
  have hs := (mul_pos_iff_of_pos_left (mul_pos (hz _ (hfD i)) (hz _ (hfD j)))).mp h
  have range : ∀ i, -Real.pi < θ (f i) ∧ θ (f i) ≤ Real.pi := fun i =>
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have r1 := range i
  have r2 := range j
  have r3 := range (i + 1)
  have pi := Real.pi_pos
  have sin_small : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi → 0 ≤ Real.sin x := fun x =>
    Real.sin_nonneg_of_nonneg_of_le_pi
  have sin_big : ∀ x : ℝ, -(2 * Real.pi) ≤ x → x ≤ -Real.pi → 0 ≤ Real.sin x := by
    intro x h1 h2
    rw [← Real.sin_add_two_pi]
    exact sin_small _ (by linarith) (by linarith)
  -- the turn from `f i` to `f j` is in `(0, π)`, directly or after adding a full turn
  have hij : (0 < θ (f j) - θ (f i) ∧ θ (f j) - θ (f i) < Real.pi) ∨
      θ (f j) - θ (f i) < -Real.pi := by
    by_contra hcon
    push Not at hcon
    refine hs.not_ge ?_
    rcases le_or_gt (θ (f j) - θ (f i)) 0 with h1 | h1
    · exact Real.sin_nonpos_of_nonpos_of_neg_pi_le h1 hcon.2
    · have h3 := hcon.1 h1
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  suffices H : 0 ≤ Real.sin (θ (f (i + 1)) - θ (f i)) ∧ 0 ≤ Real.sin (θ (f j) - θ (f (i + 1))) from
    ⟨mul_nonneg (by positivity) H.1, mul_nonneg (by positivity) H.2⟩
  by_cases hi : i = Fin.last m
  · have h0 : i + 1 = 0 := by rw [hi, Fin.last_add_one]
    have h1 := mono j i (hi ▸ Fin.le_last j)
    have h3 := mono 0 j (Fin.zero_le j)
    have h4 : θ (f j) - θ (f i) < -Real.pi := hij.resolve_left fun h => by linarith [h.1]
    rw [h0] at r3 ⊢
    exact ⟨sin_big _ (by linarith) (by linarith), sin_small _ (by linarith) (by linarith)⟩
  · have h1 := mono _ _ (Fin.lt_add_one_iff.mpr (Fin.lt_last_iff_ne_last.mpr hi)).le
    rcases hij with h2 | h2
    · have h3 : i < j := by
        by_contra h4
        linarith [mono _ _ (not_lt.mp h4), h2.1]
      have h4 := mono _ _ (Fin.add_one_le_of_lt h3)
      exact ⟨sin_small _ (by linarith) (by linarith), sin_small _ (by linarith) (by linarith)⟩
    · exact ⟨sin_small _ (by linarith) (by linarith), sin_big _ (by linarith) (by linarith)⟩

end Directions

/-! ### The regions met by a sweep around an axis -/

section Region

/-- The region labelled `(x, true)` is the cone at `x`, and the region labelled `(x, false)` is the
opposite of this cone. -/
private def Region (A : Finset E³) (c : E³ × Bool) (v : E³) : Prop :=
  (if c.2 then v else -v) ∈ nbrCone A c.1

/-- Region `c` meets the half-plane through `u` bounded by the axis `ℝ N`. -/
private def Active (A : Finset E³) (N u : E³) (c : E³ × Bool) : Prop :=
  ∃ t : ℝ, Region A c (u + t • N)

/-- On some line parallel to `N` other than the axis `ℝ N`, region `c` has a point above, that is,
further in the direction `N` than, a point of region `c'`. -/
private def Above (A : Finset E³) (N : E³) (c c' : E³ × Bool) : Prop :=
  ∃ (v : E³) (t : ℝ), (∀ r : ℝ, v ≠ r • N) ∧ 0 < t ∧ Region A c (v + t • N) ∧ Region A c' v

/-- The relation `Above`, completed so that a cone comes before an opposite cone if neither is above
the other. -/
private def Before (A : Finset E³) (N : E³) (c c' : E³ × Bool) : Prop :=
  c ≠ c' ∧ (Above A N c c' ∨ (¬ Above A N c' c ∧ c.2 = true ∧ c'.2 = false))

/-- The axis `ℝ N` avoids the edge directions, and only opposite edge directions lie in a common
plane with it. -/
private structure Generic (A : Finset E³) (N : E³) : Prop where
  ne_smul : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ∀ c : ℝ, N ≠ c • (y - x)
  det_ne : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ∀ x' ∈ A, ∀ y' ∈ A, dist x' y' = 1 →
    det3 N (y - x) (y' - x') = 0 → y' - x' = y - x ∨ y' - x' = -(y - x)

variable {A : Finset E³} {N : E³} {c c' : E³ × Bool} {x y v w : E³}

private lemma region_true : Region A (x, true) v ↔ v ∈ nbrCone A x := by simp [Region]

private lemma region_false : Region A (x, false) v ↔ -v ∈ nbrCone A x := by simp [Region]

private lemma Region.add (hv : Region A c v) (hw : Region A c w) : Region A c (v + w) := by
  obtain ⟨x, _ | _⟩ := c
  · rw [region_false] at *; rw [neg_add]; exact add_mem hv hw
  · rw [region_true] at *; exact add_mem hv hw

private lemma Region.smul {r : ℝ} (hr : 0 ≤ r) (hv : Region A c v) : Region A c (r • v) := by
  obtain ⟨x, _ | _⟩ := c
  · rw [region_false] at *; rw [← smul_neg]; exact (nbrCone A x).smul_mem hr hv
  · rw [region_true] at *; exact (nbrCone A x).smul_mem hr hv

private lemma Generic.edge_ne (hN : Generic A N) (hx : x ∈ A) (hy : y ∈ A) (d : dist x y = 1)
    (r : ℝ) : y - x ≠ r • N := by
  intro h
  have hr : r ≠ 0 := by
    rintro rfl
    exact ne_of_dist_eq_one d (sub_eq_zero.mp (by rw [h, zero_smul]))
  exact hN.ne_smul x hx y hy d r⁻¹ ((eq_inv_smul_iff₀ hr).mpr h.symm)

private lemma Generic.edge_add_ne (hN : Generic A N) (hx : x ∈ A) (hy : y ∈ A) (d : dist x y = 1)
    (t r : ℝ) : y - x + t • N ≠ r • N := fun h =>
  hN.edge_ne hx hy d (r - t) (by rw [sub_smul, ← h, add_sub_cancel_right])

/-- A region that meets two half-planes less than a half-turn apart meets those between them. -/
private lemma active_of_sector {u u' : E³} (hu : Active A N u c) (hu' : Active A N u' c)
    (h : 0 < det3 N u u') (h1 : 0 ≤ det3 N u v) (h3 : 0 ≤ det3 N v u') : Active A N v c := by
  obtain ⟨s, hs⟩ := hu
  obtain ⟨s', hs'⟩ := hu'
  have h4 := ((hs.smul h3).add (hs'.smul h1)).smul (inv_nonneg.mpr h.le)
  refine ⟨(det3 N u u')⁻¹ * (det3 N v u' * s + det3 N u v * s' - det3 v u u'), ?_⟩
  convert h4 using 1
  nth_rewrite 1 [(eq_inv_smul_iff₀ h.ne').mpr (det3_smul_eq N u u' v)]
  module

variable (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1)
include hA

/-- The cones at two different points meet only in `0`. -/
private lemma eq_zero_of_mem_cones (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (hv : v ∈ nbrCone A x)
    (hv' : v ∈ nbrCone A y) : v = 0 := by
  by_contra h0
  have h1 := inner_pos_of_mem hA hy hxy.symm hv h0
  have h2 := inner_pos_of_mem hA hx hxy hv' h0
  rw [← neg_sub, inner_neg_left] at h1
  linarith

/-- An edge is determined by its direction. -/
private lemma edge_injective {x' y' : E³} (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
    (d : dist x y = 1) (d' : dist x' y' = 1) (h : y' - x' = y - x) : x' = x ∧ y' = y := by
  have h1 : x' = x := by
    by_contra hne
    have h0 := eq_zero_of_mem_cones hA hx hx' (Ne.symm hne) (sub_mem_nbrCone hy d)
      (h ▸ sub_mem_nbrCone hy' d')
    exact ne_of_dist_eq_one d (sub_eq_zero.mp h0)
  subst h1
  exact ⟨rfl, sub_left_injective h⟩

/-- On the half-plane through an edge direction, two regions meet at most in that direction, and
only if they are the two regions that share it. -/
private lemma eq_of_common_point (hN : Generic A N) (hx : x ∈ A) (hy : y ∈ A) (d : dist x y = 1)
    (hc : c.1 ∈ A) (hc' : c'.1 ∈ A) (hne : c ≠ c') {t : ℝ} (h : Region A c (y - x + t • N))
    (h' : Region A c' (y - x + t • N)) :
    (c = (x, true) ∧ c' = (y, false)) ∨ (c = (y, false) ∧ c' = (x, true)) := by
  have p0 : y - x + t • N ≠ 0 := by simpa using hN.edge_add_ne hx hy d t 0
  have key : ∀ a ∈ A, ∀ b ∈ A, y - x + t • N ∈ nbrCone A a → -(y - x + t • N) ∈ nbrCone A b →
      a = x ∧ b = y := by
    intro a ha b hb h1 h3
    obtain ⟨dab, hp⟩ := eq_smul_of_mem_of_neg_mem hA ha hb h1 h3 p0
    set r := ‖y - x + t • N‖
    have hr0 : 0 < r := norm_pos_iff.mpr p0
    have h4 : r * det3 N (y - x) (b - a) = 0 := by
      calc r * det3 N (y - x) (b - a) = det3 N (y - x) (r • (b - a)) := by
            simp only [det3_eq, PiLp.smul_apply, smul_eq_mul]; ring
        _ = 0 := by
            rw [← hp]; simp only [det3_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rcases hN.det_ne x hx y hy d a ha b hb dab ((mul_eq_zero.mp h4).resolve_left hr0.ne') with
      h7 | h7
    · obtain ⟨rfl, rfl⟩ := edge_injective hA hx hy ha hb d dab h7
      exact ⟨rfl, rfl⟩
    · refine absurd ?_ (hN.edge_ne hx hy d ((r + 1)⁻¹ * -t))
      rw [h7, smul_neg] at hp
      rw [mul_smul, eq_inv_smul_iff₀ (by positivity), add_smul, one_smul, neg_smul,
        ← neg_eq_iff_eq_neg.mpr hp]
      abel
  obtain ⟨a, _ | _⟩ := c <;> obtain ⟨b, _ | _⟩ := c' <;>
    simp only [region_true, region_false] at h h' <;> dsimp only at hc hc'
  · exact absurd (neg_eq_zero.mp (eq_zero_of_mem_cones hA hc hc' (by rintro rfl; exact hne rfl)
      h h')) p0
  · obtain ⟨rfl, rfl⟩ := key b hc' a hc h' h
    exact Or.inr ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := key a hc b hc' h h'
    exact Or.inl ⟨rfl, rfl⟩
  · exact absurd (eq_zero_of_mem_cones hA hc hc' (by rintro rfl; exact hne rfl) h h') p0

/-- If, on some line parallel to `N` other than the axis `ℝ N`, the cone at `x` has a point above a
point of the cone at `y`, then `y` is further than `x` in the direction `N`. -/
private lemma inner_axis_pos {t : ℝ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (ht : 0 < t)
    (hv : ∀ r : ℝ, v ≠ r • N) (h : v + t • N ∈ nbrCone A x) (h' : v ∈ nbrCone A y) :
    0 < ⟪y - x, N⟫ := by
  have h1 := inner_pos_of_mem hA hy hxy.symm h fun h0 =>
    hv (-t) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0)
  have h2 := inner_pos_of_mem hA hx hxy h' (by simpa using hv 0)
  rw [inner_add_right, real_inner_smul_right] at h1
  rw [← neg_sub, inner_neg_left] at h2
  exact (mul_pos_iff_of_pos_left ht).mp (by linarith)

/-- A region contains no line. -/
private lemma eq_zero_of_region_neg (hc : c.1 ∈ A) (hv : Region A c v) (hv' : Region A c (-v)) :
    v = 0 := by
  obtain ⟨x, _ | _⟩ := c
  · rw [region_false] at hv hv'
    exact neg_eq_zero.mp (eq_zero_of_mem_of_neg_mem hA hc hv hv')
  · rw [region_true] at hv hv'
    exact eq_zero_of_mem_of_neg_mem hA hc hv hv'

variable (h2 : TwoNbrs A) (hN : Generic A N)
include h2 hN

/-- Two different regions are not each above the other. -/
private lemma not_above_of_above (hc : c.1 ∈ A) (hc' : c'.1 ∈ A) (hne : c ≠ c')
    (h : Above A N c c') : ¬ Above A N c' c := by
  rintro ⟨w, s, hw, hs, h4, h5⟩
  obtain ⟨v, t, hv, ht, h1, h3⟩ := h
  have nz : ∀ {v : E³} {t : ℝ}, (∀ r : ℝ, v ≠ r • N) → v + t • N ≠ 0 := fun hv h =>
    hv _ (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h)
  have neg : ∀ {v : E³}, (∀ r : ℝ, v ≠ r • N) → ∀ r : ℝ, -v ≠ r • -N := fun hv r h =>
    hv r (neg_injective (h.trans (smul_neg r N)))
  obtain ⟨a, _ | _⟩ := c <;> obtain ⟨b, _ | _⟩ := c' <;>
    simp only [region_true, region_false] at h1 h3 h4 h5 <;> dsimp only at hc hc'
  · have hab : a ≠ b := by rintro rfl; exact hne rfl
    have k1 := inner_axis_pos hA hc hc' hab ht (neg hv) (by rwa [smul_neg, ← neg_add]) h3
    have k2 := inner_axis_pos hA hc' hc hab.symm hs (neg hw) (by rwa [smul_neg, ← neg_add]) h5
    rw [← neg_sub, inner_neg_left] at k2
    linarith
  · refine false_of_crossing hA h2 (x := b) (y := a) hc' hc hN.ne_smul (v := w + s • N) (v' := w)
      (w := v) (w' := v + t • N) h4 h3 h5 h1 (nz hw) ht hs ?_ ?_ <;> abel
  · refine false_of_crossing hA h2 (x := a) (y := b) hc hc' hN.ne_smul (v := v + t • N) (v' := v)
      (w := w) (w' := w + s • N) h1 h5 h3 h4 (nz hv) hs ht ?_ ?_ <;> abel
  · have hab : a ≠ b := by rintro rfl; exact hne rfl
    have k1 := inner_axis_pos hA hc hc' hab ht hv h1 h3
    have k2 := inner_axis_pos hA hc' hc hab.symm hs hw h4 h5
    rw [← neg_sub, inner_neg_left] at k2
    linarith

private lemma not_before_of_before (hc : c.1 ∈ A) (hc' : c'.1 ∈ A) (h : Before A N c c') :
    ¬ Before A N c' c := by
  rintro ⟨_, h'⟩
  obtain ⟨hne, h⟩ := h
  rcases h with h | h <;> rcases h' with h' | h'
  · exact not_above_of_above hA h2 hN hc hc' hne h h'
  · exact h'.1 h
  · exact h.1 h'
  · exact Bool.false_ne_true (h'.2.2.symm.trans h.2.1)

variable {S : Finset (E³ × Bool)} (hx : x ∈ A) (hy : y ∈ A) (d : dist x y = 1)
  (hS : ∀ c ∈ S, c.1 ∈ A ∧ Active A N (y - x) c)
include hx hy d hS

/-- On the half-plane through an edge direction, the relation `Before` is given by a height, except
for the two regions sharing that direction. -/
private lemma exists_height : ∃ h : E³ × Bool → ℝ, h (x, true) = 0 ∧ h (y, false) = 0 ∧
    ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' →
      (h c' < h c → Before A N c c') ∧ (Before A N c c' → h c' ≤ h c) ∧
      (h c = h c' → (c = (x, true) ∧ c' = (y, false)) ∨ (c = (y, false) ∧ c' = (x, true))) := by
  classical
  let h (c : E³ × Bool) : ℝ :=
    if c = (x, true) ∨ c = (y, false) then 0 else if hc : Active A N (y - x) c then hc.choose else 0
  have hreg : ∀ c ∈ S, Region A c (y - x + h c • N) := by
    intro c hc
    by_cases h1 : c = (x, true) ∨ c = (y, false)
    · rw [show h c = 0 from ite_eq_left h1, zero_smul, add_zero]
      rcases h1 with rfl | rfl
      · rw [region_true]; exact sub_mem_nbrCone hy d
      · rw [region_false, neg_sub]; exact sub_mem_nbrCone hx (by rw [dist_comm, d])
    · rw [show h c = (hS c hc).2.choose by simp only [h, ite_eq_right h1, dite_eq_left (hS c hc).2]]
      exact (hS c hc).2.choose_spec
  have above : ∀ c ∈ S, ∀ c' ∈ S, h c' < h c → Above A N c c' := by
    intro c hc c' hc' hlt
    refine ⟨y - x + h c' • N, h c - h c', hN.edge_add_ne hx hy d _, sub_pos.mpr hlt, ?_,
      hreg c' hc'⟩
    rw [sub_smul, add_assoc, add_sub_cancel]; exact hreg c hc
  refine ⟨h, by simp [h], by simp [h], fun c hc c' hc' hne =>
    ⟨fun hlt => ⟨hne, Or.inl (above c hc c' hc' hlt)⟩, fun hb => ?_, fun he =>
      eq_of_common_point hA hN hx hy d (hS c hc).1 (hS c' hc').1 hne (hreg c hc)
        (he ▸ hreg c' hc')⟩⟩
  by_contra hlt
  exact not_before_of_before hA h2 hN (hS c hc).1 (hS c' hc').1 hb
    ⟨hne.symm, Or.inl (above c' hc' c hc (not_le.mp hlt))⟩

/-- `Before` is a strict total order on regions that meet the half-plane through an edge
direction. -/
private lemma strictTotalOn_active : StrictTotalOn (Before A N) S := by
  obtain ⟨h, _, _, hh⟩ := exists_height hA h2 hN hx hy d hS
  refine ⟨fun a ha b hb => not_before_of_before hA h2 hN (hS a ha).1 (hS b hb).1, ?_, ?_⟩
  · intro a ha b hb hab
    rcases lt_trichotomy (h a) (h b) with h4 | h4 | h4
    · exact Or.inr ((hh b hb a ha hab.symm).1 h4)
    · by_cases h5 : Above A N b a
      · exact Or.inr ⟨hab.symm, Or.inl h5⟩
      · by_cases h6 : Above A N a b
        · exact Or.inl ⟨hab, Or.inl h6⟩
        · rcases (hh a ha b hb hab).2.2 h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨hab, Or.inr ⟨h5, rfl, rfl⟩⟩
          · exact Or.inr ⟨hab.symm, Or.inr ⟨h6, rfl, rfl⟩⟩
    · exact Or.inl ((hh a ha b hb hab).1 h4)
  · intro a ha b hb e he h1 h3
    have k1 := hh a ha b hb h1.1
    have k2 := hh b hb e he h3.1
    have hae : a ≠ e := by
      rintro rfl
      exact not_before_of_before hA h2 hN (hS a ha).1 (hS b hb).1 h1 h3
    refine (hh a ha e he hae).1
      (lt_of_le_of_ne ((k2.2.1 h3).trans (k1.2.1 h1)) fun h4 => hae ?_)
    have h5 : h a = h b := le_antisymm (h4 ▸ k2.2.1 h3) (k1.2.1 h1)
    rcases k1.2.2 h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases k2.2.2 (h5.symm.trans h4.symm) with ⟨h6, h7⟩ | ⟨h6, h7⟩
    exacts [absurd h6 (by simp), h7.symm, h7.symm, absurd h6 (by simp)]

/-- The two regions sharing an edge direction are consecutive on the half-plane through it. -/
private lemma pair_mem_bichromatic (hxS : (x, true) ∈ S) (hyS : (y, false) ∈ S) (a b : E³ × Bool)
    (hab : (a = (x, true) ∧ b = (y, false)) ∨ (a = (y, false) ∧ b = (x, true)))
    (hbef : Before A N a b) : (a, b) ∈ bichromatic (Before A N) Prod.snd S := by
  obtain ⟨h, h0, h0', hh⟩ := exists_height hA h2 hN hx hy d hS
  obtain ⟨ha, hb, hab0, hcol⟩ : a ∈ S ∧ b ∈ S ∧ h a = h b ∧ a.2 ≠ b.2 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hxS, hyS, h0.trans h0'.symm, by simp⟩, ⟨hyS, hxS, h0'.trans h0.symm, by simp⟩]
  refine mem_bichromatic.mpr ⟨⟨ha, hb⟩, hcol, hbef, fun e he h1 h3 => h3.1 ?_⟩
  have k1 := hh a ha e he h1.1
  have h5 : h a = h e := le_antisymm (hab0 ▸ (hh e he b hb h3.1).2.1 h3) (k1.2.1 h1)
  rcases k1.2.2 h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;> rcases hab with ⟨h8, h9⟩ | ⟨h8, h9⟩
  exacts [h7.trans h9.symm, absurd (h6.symm.trans h8) (by simp),
    absurd (h6.symm.trans h8) (by simp), h7.trans h9.symm]

omit h2 hx hy d hS in
/-- If `N` is in the cone at `x₀`, then the axis `ℝ N` meets only the two regions of `x₀`. -/
private lemma eq_zero_of_region_axis {x₀ : E³} (hx₀ : x₀ ∈ A) (hN₀ : N ∈ nbrCone A x₀)
    (hc : c.1 ∈ A) (hne : c.1 ≠ x₀) (hN0 : N ≠ 0) {t : ℝ} (h : Region A c (t • N)) : t = 0 := by
  have h1 : N ∉ nbrCone A c.1 := fun h => hN0 (eq_zero_of_mem_cones hA hc hx₀ hne h hN₀)
  have h3 : -N ∉ nbrCone A c.1 := fun h => by
    obtain ⟨h4, h5⟩ := eq_smul_of_mem_of_neg_mem hA hx₀ hc hN₀ h hN0
    exact hN.ne_smul x₀ hx₀ c.1 hc h4 _ h5
  by_contra ht
  have h4 := h.smul (inv_nonneg.mpr (abs_nonneg t))
  rw [smul_smul] at h4
  unfold Region at h4
  rcases lt_or_gt_of_ne ht with ht | ht
  · rw [abs_of_neg ht, inv_neg, neg_mul, inv_mul_cancel₀ ht.ne, neg_smul, one_smul, neg_neg] at h4
    split_ifs at h4
    exacts [h3 h4, h1 h4]
  · rw [abs_of_pos ht, inv_mul_cancel₀ ht.ne', one_smul] at h4
    split_ifs at h4
    exacts [h1 h4, h3 h4]

end Region

/-! ### The upper bound -/

section Upper

variable {A : Finset E³} (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1)
include hA

/-- If `x₀` has three neighbours, then its cone contains a nonzero vector `N` in general position
with respect to the edge directions such that the cone meets every line parallel to `N`. -/
private lemma exists_axis (h2 : TwoNbrs A) {x₀ : E³} (hx₀ : x₀ ∈ A) {y : Fin 3 → E³}
    (hy : Function.Injective y) (hyA : ∀ i, y i ∈ A ∧ dist x₀ (y i) = 1) :
    ∃ N, N ≠ 0 ∧ Generic A N ∧ N ∈ nbrCone A x₀ ∧ ∀ v, ∃ t : ℝ, v + t • N ∈ nbrCone A x₀ := by
  classical
  have hu := linearIndependent_nbrs hA h2 hx₀ hy hyA
  let D := (A ×ˢ A).filter fun p => dist p.1 p.2 = 1
  let P := ((D ×ˢ D).image fun p => (p.1.2 - p.1.1, p.2.2 - p.2.1)).filter
    fun q => q.2 ≠ 0 ∧ ∀ c : ℝ, q.1 ≠ c • q.2
  obtain ⟨a, ha, hP⟩ := exists_generic hu P fun p hp => (mem_filter.mp hp).2
  set N := ∑ i, a i • (y i - x₀) with hNdef
  have hcone : ∀ c : Fin 3 → ℝ, (∀ i, 0 ≤ c i) → ∑ i, c i • (y i - x₀) ∈ nbrCone A x₀ :=
    fun c hc => sum_mem fun i _ =>
      (nbrCone A x₀).smul_mem (hc i) (sub_mem_nbrCone (hyA i).1 (hyA i).2)
  have hN0 : N ≠ 0 := fun h0 => (ha 0).ne' (Fintype.linearIndependent_iff.mp hu a h0 0)
  have hdet : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → ∀ x' ∈ A, ∀ y' ∈ A, dist x' y' = 1 →
      det3 N (y - x) (y' - x') = 0 → y' - x' = y - x ∨ y' - x' = -(y - x) := by
    intro x hx y hy d x' hx' y' hy' d' h0
    by_contra hcon
    push Not at hcon
    refine hP (y - x, y' - x') (mem_filter.mpr ⟨mem_image.mpr ⟨((x, y), (x', y')), ?_, rfl⟩,
      sub_ne_zero.mpr (ne_of_dist_eq_one d'), fun c hc => ?_⟩) h0
    · simp only [D, mem_product, mem_filter]
      exact ⟨⟨⟨hx, hy⟩, d⟩, ⟨hx', hy'⟩, d'⟩
    · dsimp only at hc
      have h1 := norm_sub_eq_one d
      rw [hc, norm_smul, norm_sub_eq_one d', mul_one, Real.norm_eq_abs] at h1
      rcases eq_or_eq_neg_of_abs_eq h1 with rfl | rfl
      · exact hcon.1 (by rw [hc, one_smul])
      · exact hcon.2 (by rw [hc, neg_smul, one_smul, neg_neg])
  refine ⟨N, hN0, ⟨fun x hx y hy d c hc => ?_, hdet⟩, hcone a fun i => (ha i).le, fun v => ?_⟩
  · obtain ⟨z, hz, dz, hzy⟩ := h2 x hx y hy d
    have h0 : det3 N (y - x) (z - x) = 0 := by
      rw [hc]; simp only [det3_eq, PiLp.smul_apply, smul_eq_mul]; ring
    rcases hdet x hx y hy d x hx z hz dz h0 with h | h
    · exact hzy (sub_left_injective h)
    · exact sub_ne_smul_sub hA hy hz d dz hzy (-1) (by rw [h, neg_smul, one_smul])
  · obtain ⟨c, rfl⟩ := exists_combination hu v
    refine ⟨∑ i, |c i| / a i, ?_⟩
    rw [hNdef, smul_sum, ← sum_add_distrib]
    simp only [smul_smul, ← add_smul]
    refine hcone _ fun i => ?_
    have h1 : |c i| / a i ≤ ∑ j, |c j| / a j :=
      single_le_sum (f := fun j => |c j| / a j) (fun j _ => div_nonneg (abs_nonneg _) (ha j).le)
        (mem_univ i)
    have h3 := mul_le_mul_of_nonneg_right h1 (ha i).le
    rw [div_mul_cancel₀ _ (ha i).ne'] at h3
    linarith [neg_abs_le (c i)]

/-- The edges can be listed so that, around the axis `ℝ N`, the direction of the edge listed next
after `f i` lies between the direction of `f i` and that of every edge less than a half-turn
further. -/
private lemma exists_edge_order {N : E³} (hN0 : N ≠ 0) (hN : Generic A N) {D : Finset (E³ × E³)}
    (hD : ∀ p, p ∈ D ↔ (p.1 ∈ A ∧ p.2 ∈ A) ∧ dist p.1 p.2 = 1) (hne : D.Nonempty) :
    ∃ (m : ℕ) (f : Fin (m + 1) → E³ × E³), Function.Injective f ∧ (∀ d, d ∈ D ↔ ∃ i, f i = d) ∧
      ∀ i j, 0 < det3 N ((f i).2 - (f i).1) ((f j).2 - (f j).1) →
        0 ≤ det3 N ((f i).2 - (f i).1) ((f (i + 1)).2 - (f (i + 1)).1) ∧
        0 ≤ det3 N ((f (i + 1)).2 - (f (i + 1)).1) ((f j).2 - (f j).1) := by
  obtain ⟨a, b, hab⟩ : ∃ a b, 0 < det3 N a b := by
    obtain ⟨⟨x, y⟩, hp⟩ := hne
    obtain ⟨⟨hx, hy⟩, d⟩ := (hD _).mp hp
    obtain ⟨v, hv⟩ := exists_det3_ne_zero hN0 (fun c => hN.edge_ne hx hy d c)
    rw [show det3 v (y - x) N = det3 N v (y - x) by simp only [det3_eq]; ring] at hv
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨y - x, v, by rw [det3_swap]; linarith⟩
    · exact ⟨v, y - x, h⟩
  have hnz : ∀ p ∈ D, det3 N a (p.2 - p.1) ≠ 0 ∨ det3 N b (p.2 - p.1) ≠ 0 := by
    rintro ⟨x, y⟩ hp
    obtain ⟨⟨hx, hy⟩, d⟩ := (hD _).mp hp
    by_contra hcon
    push Not at hcon
    have h1 := det3_smul_eq N a b (y - x)
    rw [det3_swap N b (y - x), hcon.1, hcon.2, neg_zero, zero_smul, zero_smul, add_zero,
      add_zero] at h1
    refine hN.edge_ne hx hy d ((det3 N a b)⁻¹ * det3 (y - x) a b) ?_
    rw [mul_smul, eq_inv_smul_iff₀ hab.ne', h1]
  obtain ⟨m, f, h1, h3, h4⟩ := exists_cyclic_order D hne (fun p => det3 N a (p.2 - p.1))
    (fun p => det3 N b (p.2 - p.1)) hnz (by
      rintro ⟨x, y⟩ hp ⟨x', y'⟩ hp' hne h
      obtain ⟨⟨hx, hy⟩, d⟩ := (hD _).mp hp
      obtain ⟨⟨hx', hy'⟩, d'⟩ := (hD _).mp hp'
      dsimp only at h hx hy d hx' hy' d' ⊢
      rw [det3_mul_det3] at h
      rcases hN.det_ne x hx y hy d x' hx' y' hy' d' ((mul_eq_zero.mp h).resolve_left hab.ne')
        with h5 | h5
      · obtain ⟨rfl, rfl⟩ := edge_injective hA hx hy hx' hy' d d' h5
        exact absurd rfl hne
      · have e : ∀ a u, det3 N a (-u) = -det3 N a u := fun a u => by
          simp only [det3_eq, PiLp.neg_apply]; ring
        rw [h5, e, e]
        rcases hnz _ hp with h6 | h6
        · nlinarith [sq_nonneg (det3 N b (y - x)), pow_pos (abs_pos.mpr h6) 2,
            sq_abs (det3 N a (y - x))]
        · nlinarith [sq_nonneg (det3 N a (y - x)), pow_pos (abs_pos.mpr h6) 2,
            sq_abs (det3 N b (y - x))])
  refine ⟨m, f, h1, h3, fun i j h => ?_⟩
  have h5 := h4 i j (by rw [det3_mul_det3]; exact mul_pos hab h)
  rw [det3_mul_det3, det3_mul_det3] at h5
  exact ⟨nonneg_of_mul_nonneg_right h5.1 hab, nonneg_of_mul_nonneg_right h5.2 hab⟩

/-- If the points of a nonempty finite set `A` in `ℝ³` have mutual distances at most `1`, and each
is at distance `1` from at least three others, then at most `4 (|A| - 1)` ordered pairs of points
of `A` are at distance `1`. -/
private theorem card_edges_le_of_three (hne : A.Nonempty)
    (h3 : ∀ x ∈ A, ∃ y : Fin 3 → E³, Function.Injective y ∧ ∀ i, y i ∈ A ∧ dist x (y i) = 1)
    (D : Finset (E³ × E³)) (hD : ∀ p, p ∈ D ↔ (p.1 ∈ A ∧ p.2 ∈ A) ∧ dist p.1 p.2 = 1) :
    D.card ≤ 2 * (2 * (A.card - 1)) := by
  classical
  have h2 : TwoNbrs A := by
    intro x hx y _ _
    obtain ⟨z, hz, hy⟩ := h3 x hx
    by_cases h : z 0 = y
    · exact ⟨z 1, (hy 1).1, (hy 1).2, fun h1 => by simpa using hz (h.trans h1.symm)⟩
    · exact ⟨z 0, (hy 0).1, (hy 0).2, h⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀, hyA₀⟩ := h3 x₀ hx₀
  obtain ⟨N, hN0, hN, hNx, hpolar⟩ := exists_axis hA h2 hx₀ hy₀ hyA₀
  obtain ⟨m, f, hf, hfD, hcyc⟩ := exists_edge_order hA hN0 hN hD
    ⟨(x₀, y₀ 0), (hD _).mpr ⟨⟨hx₀, (hyA₀ 0).1⟩, (hyA₀ 0).2⟩⟩
  have hfe : ∀ i, ((f i).1 ∈ A ∧ (f i).2 ∈ A) ∧ dist (f i).1 (f i).2 = 1 := fun i =>
    (hD _).mp ((hfD _).mpr ⟨i, rfl⟩)
  let U : Finset (E³ × Bool) := A ×ˢ univ
  let act (i : Fin (m + 1)) := U.filter (Active A N ((f i).2 - (f i).1))
  have hact : ∀ i, ∀ c ∈ act i, c.1 ∈ A ∧ Active A N ((f i).2 - (f i).1) c := fun i c hc =>
    ⟨(mem_product.mp (mem_filter.mp hc).1).1, (mem_filter.mp hc).2⟩
  have mem_act : ∀ {i c}, c.1 ∈ A → Active A N ((f i).2 - (f i).1) c → c ∈ act i := fun hc h =>
    mem_filter.mpr ⟨mem_product.mpr ⟨hc, mem_univ _⟩, h⟩
  have start : ∀ i, ((f i).1, true) ∈ act i ∧ ((f i).2, false) ∈ act i := fun i =>
    ⟨mem_act (hfe i).1.1 ⟨0, by
      rw [zero_smul, add_zero, region_true]; exact sub_mem_nbrCone (hfe i).1.2 (hfe i).2⟩,
     mem_act (hfe i).1.2 ⟨0, by
      rw [zero_smul, add_zero, region_false, neg_sub]
      exact sub_mem_nbrCone (hfe i).1.1 (by rw [dist_comm, (hfe i).2])⟩⟩
  have hord : ∀ i, StrictTotalOn (Before A N) (act i) := fun i =>
    strictTotalOn_active hA h2 hN (hfe i).1.1 (hfe i).1.2 (hfe i).2 (hact i)
  -- the two regions sharing the direction of an edge, in their order
  let g (d : E³ × E³) : (E³ × Bool) × (E³ × Bool) :=
    if Before A N (d.1, true) (d.2, false) then ((d.1, true), (d.2, false))
    else ((d.2, false), (d.1, true))
  have hg : Function.Injective g := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    dsimp only [g] at h
    split_ifs at h <;> simp_all
  -- a region away from the axis does not meet both an edge direction and the opposite one
  have miss : ∀ c : E³ × Bool, c.1 ∈ A → c.1 ≠ x₀ → ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      Active A N (y - x) c → ¬ Active A N (-(y - x)) c := by
    rintro c hc hcx x hx y hy d ⟨s, hs⟩ ⟨t, ht⟩
    have h0 : s + t = 0 := by
      refine eq_zero_of_region_axis hA hN hx₀ hNx hc hcx hN0 ?_
      convert hs.add ht using 1
      module
    refine hN.edge_add_ne hx hy d s 0 ?_
    rw [zero_smul]
    refine eq_zero_of_region_neg hA hc hs ?_
    convert ht using 1
    rw [show t = -s by linarith]; module
  have main := card_le_two_mul_of_sweep (col := Prod.snd) act (fun i => filter_subset _ _) hord
    (D.image g) ?_ ?_ (A.erase x₀ ×ˢ univ) ?_ ?_
  · rw [card_image_of_injective _ hg, card_product, card_erase_of_mem hx₀, card_univ,
      Fintype.card_bool] at main
    omega
  · intro p hp
    obtain ⟨d, hd, rfl⟩ := mem_image.mp hp
    obtain ⟨i, rfl⟩ := (hfD d).mp hd
    have hp := pair_mem_bichromatic hA h2 hN (hfe i).1.1 (hfe i).1.2 (hfe i).2 (hact i)
      (start i).1 (start i).2
    refine ⟨i, ?_⟩
    dsimp only [g]
    split_ifs with h
    · exact hp _ _ (Or.inl ⟨rfl, rfl⟩) h
    · exact hp _ _ (Or.inr ⟨rfl, rfl⟩)
        (((hord i).total _ (start i).1 _ (start i).2 (by simp)).resolve_left h)
  · intro p hp
    obtain ⟨⟨x, y⟩, hd, rfl⟩ := mem_image.mp hp
    obtain ⟨⟨hx, hy⟩, d⟩ := (hD _).mp hd
    dsimp only at hx hy d
    obtain ⟨i, hi⟩ := (hfD (y, x)).mp ((hD _).mpr ⟨⟨hy, hx⟩, by rw [dist_comm, d]⟩)
    obtain ⟨j, hj⟩ := (hfD (x, y)).mp hd
    refine ⟨i, fun hmem => ?_⟩
    have hmem' : (x, true) ∈ act i ∧ (y, false) ∈ act i := by
      have h1 := (mem_bichromatic.mp hmem).1
      dsimp only [g] at h1
      split_ifs at h1
      exacts [h1, h1.symm]
    have e1 := (hact j _ (start j).1).2
    have e2 := (hact j _ (start j).2).2
    have e3 := (hact i _ hmem'.1).2
    have e4 := (hact i _ hmem'.2).2
    rw [hj] at e1 e2
    rw [hi, show ((y, x) : E³ × E³).2 - ((y, x) : E³ × E³).1 = -(y - x) by simp] at e3 e4
    by_cases hx0 : x = x₀
    · exact miss (y, false) hy (fun h => ne_of_dist_eq_one d (h.trans hx0.symm)) x hx y hy d e2 e4
    · exact miss (x, true) hx hx0 x hx y hy d e1 e3
  · rintro ⟨x, b⟩ hc hcT i
    have hx : x = x₀ := by
      by_contra hne
      exact hcT (mem_product.mpr ⟨mem_erase.mpr ⟨hne, (mem_product.mp hc).1⟩, mem_univ _⟩)
    subst hx
    refine mem_act hx₀ ?_
    cases b
    · obtain ⟨t, ht⟩ := hpolar (-((f i).2 - (f i).1))
      refine ⟨-t, ?_⟩
      rw [region_false]
      convert ht using 1
      module
    · obtain ⟨t, ht⟩ := hpolar ((f i).2 - (f i).1)
      exact ⟨t, region_true.mpr ht⟩
  · intro c hc
    obtain ⟨hcx, hcA⟩ := mem_erase.mp (mem_product.mp hc).1
    refine card_le_one.mpr fun i hi j hj => ?_
    rw [mem_filter] at hi hj
    by_contra hij
    have ai := (hact i c hi.2.1).2
    have aj := (hact j c hj.2.1).2
    rcases lt_trichotomy (det3 N ((f i).2 - (f i).1) ((f j).2 - (f j).1)) 0 with h | h | h
    · have h' : 0 < det3 N ((f j).2 - (f j).1) ((f i).2 - (f i).1) := by rw [det3_swap]; linarith
      obtain ⟨k1, k2⟩ := hcyc j i h'
      exact hj.2.2 (mem_act hcA (active_of_sector aj ai h' k1 k2))
    · rcases hN.det_ne _ (hfe i).1.1 _ (hfe i).1.2 (hfe i).2 _ (hfe j).1.1 _ (hfe j).1.2 (hfe j).2 h
        with h' | h'
      · obtain ⟨h4, h5⟩ := edge_injective hA (hfe i).1.1 (hfe i).1.2 (hfe j).1.1 (hfe j).1.2
          (hfe i).2 (hfe j).2 h'
        exact hij (hf (Prod.ext h4.symm h5.symm))
      · rw [h'] at aj
        exact miss c hcA hcx _ (hfe i).1.1 _ (hfe i).1.2 (hfe i).2 ai aj
    · obtain ⟨k1, k2⟩ := hcyc i j h
      exact hi.2.2 (mem_act hcA (active_of_sector ai aj h k1 k2))

omit hA in
open Classical in
/-- Removing the point `x` removes at most two ordered pairs for each neighbour of `x`. -/
private lemma unitPairCount_le_erase (A : Finset E³) (x : E³) :
    unitPairCount A ≤ unitPairCount (A.erase x) + 2 * (A.filter fun y => dist x y = 1).card := by
  unfold unitPairCount
  set B := A.filter fun y => dist x y = 1
  have hsub : A.offDiag.filter (fun p => dist p.1 p.2 = 1) ⊆
      (A.erase x).offDiag.filter (fun p => dist p.1 p.2 = 1) ∪
        (B.image (fun y => (x, y)) ∪ B.image (fun y => (y, x))) := by
    rintro ⟨a, b⟩ hp
    simp only [mem_filter, mem_offDiag] at hp
    obtain ⟨⟨ha, hb, hab⟩, d⟩ := hp
    simp only [mem_union, mem_filter, mem_offDiag, mem_erase, mem_image, B, Prod.mk.injEq]
    by_cases h1 : a = x
    · subst h1; exact Or.inr (Or.inl ⟨b, ⟨hb, d⟩, rfl, rfl⟩)
    · by_cases h2 : b = x
      · subst h2; exact Or.inr (Or.inr ⟨a, ⟨ha, by rw [dist_comm, d]⟩, rfl, rfl⟩)
      · exact Or.inl ⟨⟨⟨h1, ha⟩, ⟨h2, hb⟩, hab⟩, d⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_union_le _ _).trans ?_
  have h1 := card_image_le (s := B) (f := fun y => (x, y))
  have h2 := card_image_le (s := B) (f := fun y => (y, x))
  omega

/-- Among `n ≥ 1` points of `ℝ³` with mutual distances at most `1`, at most `2 (n - 1)` pairs, that
is `4 (n - 1)` ordered pairs, are at distance `1`. -/
private theorem unitPairCount_le : unitPairCount A ≤ 2 * (2 * (A.card - 1)) := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp [unitPairCount]
    by_cases h3 : ∀ x ∈ A, 3 ≤ (A.filter fun y => dist x y = 1).card
    · refine card_edges_le_of_three hA hne (fun x hx => ?_) _ fun p => ?_
      · obtain ⟨t, ht, htc⟩ := exists_subset_card_eq (h3 x hx)
        let e := t.equivFinOfCardEq htc
        exact ⟨fun i => (e.symm i : E³), Subtype.val_injective.comp e.symm.injective,
          fun i => mem_filter.mp (ht (e.symm i).2)⟩
      · simp only [mem_filter, mem_offDiag]
        exact ⟨fun h => ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩,
          fun h => ⟨⟨h.1.1, h.1.2, (ne_of_dist_eq_one h.2).symm⟩, h.2⟩⟩
    · push Not at h3
      obtain ⟨x, hx, hlt⟩ := h3
      have h5 : unitPairCount A ≤ unitPairCount (A.erase x) + 2 * 2 :=
        (unitPairCount_le_erase A x).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (by convert Nat.lt_succ_iff.mp hlt)) _)
      have h6 := ih (A.erase x) (erase_ssubset hx) fun a ha b hb =>
        hA a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
      rw [card_erase_of_mem hx] at h6
      have h7 := hne.card_pos
      by_cases h8 : A.card = 1
      · obtain ⟨a, rfl⟩ := card_eq_one.mp h8
        simp [unitPairCount]
      · omega

end Upper

/-! ### The sharp example -/

section Sharp

/-- The point with coordinates `(√(3 / 4 - s ^ 2), s, 0)`. -/
private noncomputable def arcPoint (s : ℝ) : E³ := !₂[√(3 / 4 - s ^ 2), s, 0]

/-- The point with coordinates `(0, 0, s)`. -/
private noncomputable def axisPoint (s : ℝ) : E³ := !₂[0, 0, s]

private lemma dist_sq (a b c a' b' c' : ℝ) :
    dist (!₂[a, b, c] : E³) !₂[a', b', c'] ^ 2 = (a - a') ^ 2 + (b - b') ^ 2 + (c - c') ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  simp [Real.dist_eq, sq_abs]

private lemma dist_axis_arc {s h : ℝ} (hs : s ^ 2 ≤ 1 / 4) (hh : h ^ 2 = 1 / 4) :
    dist (axisPoint h) (arcPoint s) = 1 := by
  have h2 := Real.sq_sqrt (show 0 ≤ 3 / 4 - s ^ 2 by linarith)
  rw [← pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero, axisPoint, arcPoint, dist_sq]
  nlinarith

private lemma dist_axis_axis : dist (axisPoint (-(1 / 2))) (axisPoint (1 / 2)) = 1 := by
  rw [← pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero, axisPoint, axisPoint, dist_sq]
  norm_num

private lemma dist_arc_arc_sq {s t : ℝ} (hs : s ^ 2 ≤ 1 / 4) (ht : t ^ 2 ≤ 1 / 4) :
    dist (arcPoint s) (arcPoint t) ^ 2 =
      3 / 2 - 2 * (√(3 / 4 - s ^ 2) * √(3 / 4 - t ^ 2)) - 2 * (s * t) := by
  have h2 := Real.sq_sqrt (show 0 ≤ 3 / 4 - s ^ 2 by linarith)
  have h3 := Real.sq_sqrt (show 0 ≤ 3 / 4 - t ^ 2 by linarith)
  rw [arcPoint, arcPoint, dist_sq]
  nlinarith

private lemma dist_arc_arc_le {s t : ℝ} (hs : s ^ 2 ≤ 1 / 4) (ht : t ^ 2 ≤ 1 / 4) :
    dist (arcPoint s) (arcPoint t) ≤ 1 := by
  have h2 : 1 / 2 ≤ √(3 / 4 - s ^ 2) * √(3 / 4 - t ^ 2) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  refine (sq_le_one_iff₀ dist_nonneg).mp ?_
  rw [dist_arc_arc_sq hs ht]
  nlinarith [sq_nonneg (s + t)]

private lemma dist_arc_ends : dist (arcPoint (-(1 / 2))) (arcPoint (1 / 2)) = 1 := by
  rw [← pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero,
    dist_arc_arc_sq (by norm_num) (by norm_num), neg_sq, Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- For `n ≥ 4`, some set of `n` points of `ℝ³` of diameter `1` has at least `2n - 2` pairs, that is
`2 (2n - 2)` ordered pairs, at distance `1`. -/
private theorem exists_le_unitPairCount (n : ℕ) (hn : 4 ≤ n) :
    ∃ A : Finset E³, A.card = n ∧ Metric.diam (A : Set E³) = 1 ∧
      2 * (2 * n - 2) ≤ unitPairCount A := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  let s (i : ℕ) : ℝ := -(1 / 2) + i / (m + 1)
  have hm : (0 : ℝ) < m + 1 := by positivity
  have hs : ∀ i ∈ range (m + 2), s i ^ 2 ≤ 1 / 4 := by
    intro i hi
    have h1 : (i : ℝ) ≤ m + 1 := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
    have h2 : (i : ℝ) / (m + 1) ≤ 1 := (div_le_one hm).mpr h1
    have h3 : 0 ≤ (i : ℝ) / (m + 1) := by positivity
    simp only [s]
    nlinarith
  have sinj : Function.Injective fun i => arcPoint (s i) := by
    intro i j h
    have h1 : s i = s j := congrArg (fun p : E³ => p 1) h
    simp only [s, add_right_inj] at h1
    exact_mod_cast (div_left_inj₀ hm.ne').mp h1
  -- two points on the axis, and `m + 2` points of an arc at distance `1` from both
  let P : Finset E³ := {axisPoint (-(1 / 2)), axisPoint (1 / 2)}
  let Q := (range (m + 2)).image fun i => arcPoint (s i)
  -- the ends of the arc
  let R : Finset E³ := {arcPoint (s 0), arcPoint (s (m + 1))}
  have hP : P.card = 2 := card_pair (ne_of_dist_eq_one dist_axis_axis).symm
  have hQ : Q.card = m + 2 := by rw [card_image_of_injective _ sinj, card_range]
  have hR : R.card = 2 := card_pair (sinj.ne (by omega))
  have hRQ : R ⊆ Q := insert_subset_iff.mpr ⟨mem_image.mpr ⟨0, by simp, rfl⟩,
    singleton_subset_iff.mpr (mem_image.mpr ⟨m + 1, by simp, rfl⟩)⟩
  have hd : ∀ {p}, p ∈ P → p ∉ Q := by
    intro p hp hq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hq
    simp only [P, mem_insert, mem_singleton] at hp
    rcases hp with h | h <;>
    · have h1 := congrArg (fun p : E³ => p 2) h
      norm_num [arcPoint, axisPoint] at h1
  have pair : ∀ {a b : E³}, dist a b = 1 → ∀ p ∈ ({a, b} : Finset E³), ∀ q ∈ ({a, b} : Finset E³),
      p ≠ q → dist p q = 1 := by
    intro a b h p hp q hq hpq
    rw [mem_insert, mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [absurd rfl hpq, h, by rw [dist_comm, h], absurd rfl hpq]
  have hPP := pair dist_axis_axis
  have hRR := pair (a := arcPoint (s 0)) (b := arcPoint (s (m + 1))) (by
    rw [show s 0 = -(1 / 2) by simp [s], show s (m + 1) = 1 / 2 by
      simp only [s]; push_cast; rw [div_self hm.ne']; norm_num]
    exact dist_arc_ends)
  have hPQ : ∀ p ∈ P, ∀ q ∈ Q, dist p q = 1 := by
    intro p hp q hq
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
    simp only [P, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl <;> exact dist_axis_arc (hs i hi) (by norm_num)
  have hle : ∀ x ∈ P ∪ Q, ∀ y ∈ P ∪ Q, dist x y ≤ 1 := by
    intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · by_cases h : x = y
      · rw [h, dist_self]; exact zero_le_one
      · exact (hPP x hx y hy h).le
    · exact (hPQ x hx y hy).le
    · rw [dist_comm]; exact (hPQ y hy x hx).le
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      exact dist_arc_arc_le (hs i hi) (hs j hj)
  refine ⟨P ∪ Q, ?_, le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one hle) ?_, ?_⟩
  · rw [card_union_of_disjoint (disjoint_left.mpr fun _ => hd), hP, hQ]; omega
  · rw [← dist_axis_axis]
    exact Metric.dist_le_diam_of_mem (P ∪ Q).finite_toSet.isBounded
      (mem_coe.mpr (mem_union_left _ (by simp [P]))) (mem_coe.mpr (mem_union_left _ (by simp [P])))
  · have hsub : (P ×ˢ Q ∪ Q ×ˢ P) ∪ (P.offDiag ∪ R.offDiag) ⊆
        (P ∪ Q).offDiag.filter fun p => dist p.1 p.2 = 1 := by
      rintro ⟨x, y⟩ hxy
      simp only [mem_union, mem_product, mem_offDiag] at hxy
      simp only [mem_filter, mem_offDiag, mem_union]
      rcases hxy with (⟨hx, hy⟩ | ⟨hx, hy⟩) | ⟨hx, hy, hne⟩ | ⟨hx, hy, hne⟩
      · exact ⟨⟨Or.inl hx, Or.inr hy, fun h => hd hx (h ▸ hy)⟩, hPQ x hx y hy⟩
      · exact ⟨⟨Or.inr hx, Or.inl hy, fun h => hd hy (h ▸ hx)⟩, by
          rw [dist_comm]; exact hPQ y hy x hx⟩
      · exact ⟨⟨Or.inl hx, Or.inl hy, hne⟩, hPP x hx y hy hne⟩
      · exact ⟨⟨Or.inr (hRQ hx), Or.inr (hRQ hy), hne⟩, hRR x hx y hy hne⟩
    have hcard : ((P ×ˢ Q ∪ Q ×ˢ P) ∪ (P.offDiag ∪ R.offDiag)).card = 2 * (2 * (m + 4) - 2) := by
      rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint, card_product,
        card_product, offDiag_card, offDiag_card, hP, hQ, hR]
      · omega
      all_goals
        rw [disjoint_left]
        rintro ⟨x, y⟩ h1 h2
        simp only [mem_union, mem_product, mem_offDiag] at h1 h2
      · exact hd h1.1 (hRQ h2.1)
      · exact hd h1.1 h2.1
      · rcases h1 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases h2 with ⟨h4, h5, _⟩ | ⟨h4, h5, _⟩
        exacts [hd h5 h3, hd h1 (hRQ h4), hd h4 h1, hd h3 (hRQ h5)]
    rw [← hcard]
    unfold unitPairCount
    convert card_le_card hsub

end Sharp

@[expose] public section

/--
Resolved true: Grünbaum, Heppes and Straszewicz independently proved Vázsonyi's conjecture that the
maximum for `n ≥ 4` points of diameter `1` in `ℝ³` is `2n - 2` (Swanepoel, §1.2). Source: T. F.
Bloom, Erdős Problems, Problem #223, https://www.erdosproblems.com/223 (status SOLVED); resolution:
H. Hopf and E. Pannwitz (1934) (d = 2); B. Grünbaum (1956), A. Heppes (1956) and S. Straszewicz
(1957) (d = 3); P. Erdős, On sets of distances of n points in Euclidean space, Magyar Tud. Akad.
Mat. Kutató Int. Közl. 5 (1960), 165-169 (d ≥ 4); K. J. Swanepoel, Unit distances and diameters in
Euclidean spaces, Discrete Comput. Geom. 41 (2009), 1-27, Swanepoel §1.2: M_2(n) = n for n ≥ 3,
M_3(n) = 2n - 2 for n ≥ 4 (Grünbaum, Heppes, Straszewicz), M_d(n) = ((p - 1)/(2p)) n² + o(n²) for d
≥ 4 (Erdős), with M_d(n) the largest number of diameters of n points in ℝ^d; erdosproblems.com/223:
f_2(n) = n (Hopf-Pannwitz), f_3(n) = 2n - 2, f_d(n) = ((p - 1)/(2p) + o(1)) n² for d ≥ 4, exact for
large n (Swanepoel), https://doi.org/10.1007/s00454-008-9082-x.
-/
public theorem spatialDiameterPairsMax_holds : spatialDiameterPairsMax := by
  have upper : ∀ A : Finset E³, Metric.diam (A : Set E³) = 1 →
      unitPairCount A ≤ 2 * (2 * A.card - 2) := by
    intro A hd
    have h := unitPairCount_le (A := A) fun x hx y hy => hd ▸
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (mem_coe.mpr hx) (mem_coe.mpr hy)
    omega
  intro n hn
  refine ⟨fun A hA hd => hA ▸ upper A hd, ?_⟩
  obtain ⟨A, hA, hd, hle⟩ := exists_le_unitPairCount n hn
  exact ⟨A, hA, hd, le_antisymm (hA ▸ upper A hd) hle⟩

end

end MathlibExt.Geometry.DiameterPairsCountErdosProblem223Wanted
