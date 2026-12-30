/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Euclidean.NinePointCircle
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

section
namespace MetaMathlibExt

open Affine Affine.Simplex EuclideanGeometry
open scoped InnerProductSpace

section WantedAux

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private lemma circumradius_mul_K (s : Triangle ℝ P) :
    2 * s.circumradius * (dist (s.points 1) (s.points 2) * s.height 0) =
      dist (s.points 1) (s.points 2) * dist (s.points 0) (s.points 2) *
        dist (s.points 0) (s.points 1) := by
  have hsine := Affine.Triangle.dist_div_sin_angle_eq_two_mul_circumradius s (i₁ := 0) (i₂ := 1)
    (i₃ := 2) (by decide) (by decide) (by decide)
  have hsin_ne : Real.sin (∠ (s.points 0) (s.points 1) (s.points 2)) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hsine
    linarith [s.circumradius_pos]
  rw [div_eq_iff hsin_ne] at hsine
  rw [s.height_eq_sin_mul_dist (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide),
    hsine]
  ring

private lemma ninePoint_vsub (s : Triangle ℝ P) :
    s.ninePointCircle.center -ᵥ s.circumcenter =
    (1 / 2 : ℝ) • (∑ j, (s.points j -ᵥ s.circumcenter)) := by
  have hcenter := s.ninePointCircle_center
  have hcent := s.centroid_vsub_eq s.circumcenter
  rw [hcenter, vadd_vsub, hcent, smul_smul]
  congr 1
  norm_num

private lemma ninePoint_sub_affine (s : Triangle ℝ P) (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    s.ninePointCircle.center -ᵥ (Finset.univ.affineCombination ℝ s.points w) =
    ∑ j, ((1 / 2 : ℝ) - w j) • (s.points j -ᵥ s.circumcenter) := by
  have hN := ninePoint_vsub s
  have hP : (∑ j, w j • (s.points j -ᵥ s.circumcenter)) =
      (Finset.univ.affineCombination ℝ s.points w) -ᵥ s.circumcenter :=
    Finset.sum_smul_vsub_const_eq_affineCombination_vsub Finset.univ w s.points s.circumcenter hw
  have hNP : s.ninePointCircle.center -ᵥ (Finset.univ.affineCombination ℝ s.points w) =
      (s.ninePointCircle.center -ᵥ s.circumcenter) -
      ((Finset.univ.affineCombination ℝ s.points w) -ᵥ s.circumcenter) := by
    rw [vsub_sub_vsub_cancel_right]
  rw [hNP, hN, ← hP]
  rw [Finset.smul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [sub_smul]

private lemma ninePoint_dist_sq (s : Triangle ℝ P) (w : Fin 3 → ℝ) (hw : ∑ i, w i = 1) :
    (dist s.ninePointCircle.center (Finset.univ.affineCombination ℝ s.points w)) ^ 2 =
    s.circumradius ^ 2 / 4 -
    (((1 / 2 : ℝ) - w 0) * ((1 / 2 : ℝ) - w 1) * (dist (s.points 0) (s.points 1)) ^ 2 +
     ((1 / 2 : ℝ) - w 0) * ((1 / 2 : ℝ) - w 2) * (dist (s.points 0) (s.points 2)) ^ 2 +
     ((1 / 2 : ℝ) - w 1) * ((1 / 2 : ℝ) - w 2) * (dist (s.points 1) (s.points 2)) ^ 2) := by
  have hNP := ninePoint_sub_affine s w hw
  have hdist : dist s.ninePointCircle.center (Finset.univ.affineCombination ℝ s.points w) =
      ‖s.ninePointCircle.center -ᵥ (Finset.univ.affineCombination ℝ s.points w)‖ := by
    rw [dist_eq_norm_vsub]
  rw [hdist, hNP]
  set c : Fin 3 → ℝ := fun j => (1 / 2 : ℝ) - w j with hc
  set v : Fin 3 → V := fun j => s.points j -ᵥ s.circumcenter with hv
  set R := s.circumradius with hR
  have hsum : c 0 + c 1 + c 2 = 1 / 2 := by
    have hw3 : w 0 + w 1 + w 2 = 1 := by
      have h := hw
      rw [Fin.sum_univ_three] at h
      exact h
    simp only [hc]
    linarith
  have hS : (∑ j, c j • v j) = c 0 • v 0 + c 1 • v 1 + c 2 • v 2 := Fin.sum_univ_three _
  have hnorm : (‖∑ j, c j • v j‖) ^ 2 = ⟪∑ j, c j • v j, ∑ j, c j • v j⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
  rw [hnorm, hS]
  have hexpand : ⟪c 0 • v 0 + c 1 • v 1 + c 2 • v 2, c 0 • v 0 + c 1 • v 1 + c 2 • v 2⟫_ℝ =
      c 0 * c 0 * ⟪v 0, v 0⟫_ℝ + c 0 * c 1 * ⟪v 0, v 1⟫_ℝ + c 0 * c 2 * ⟪v 0, v 2⟫_ℝ +
      c 1 * c 0 * ⟪v 1, v 0⟫_ℝ + c 1 * c 1 * ⟪v 1, v 1⟫_ℝ + c 1 * c 2 * ⟪v 1, v 2⟫_ℝ +
      c 2 * c 0 * ⟪v 2, v 0⟫_ℝ + c 2 * c 1 * ⟪v 2, v 1⟫_ℝ + c 2 * c 2 * ⟪v 2, v 2⟫_ℝ := by
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial]
    ring
  rw [hexpand]
  have hv_inner (j k : Fin 3) :
      ⟪v j, v k⟫_ℝ = R ^ 2 - (dist (s.points j) (s.points k)) ^ 2 / 2 :=
    s.inner_vsub_circumcenter_vsub_circumcenter j k
  simp only [hv_inner, dist_self, dist_comm (s.points 1) (s.points 0),
    dist_comm (s.points 2) (s.points 0), dist_comm (s.points 2) (s.points 1)]
  simp only [hc]
  linear_combination R ^ 2 * (c 0 + c 1 + c 2 + 1 / 2) * hsum

/-- Let `a`, `b`, `c`, `K` be positive reals with `K = a * h₀ = b * h₁ = c * h₂`, where `hᵢ` is
the height of the triangle `s` from vertex `i`. For a set `signs` of vertices, let `m j` be
entry `j` of `![a, b, c]`, negated when `j ∈ signs`. If the unnormalized excenter weights for
`signs` have positive sum, then `0 < ∑ j, m j`, the excenter weights are `m j / ∑ j, m j` and the
exradius is `K / ∑ j, m j`. -/
private lemma excenterWeights_eq_signed_sides (s : Triangle ℝ P) (a b c K : ℝ)
    (signs : Finset (Fin 3)) (m : Fin 3 → ℝ)
    (hm : ∀ j, m j = (if j ∈ signs then -1 else 1) * ![a, b, c] j)
    (hK : K = a * s.height 0)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hK_pos : 0 < K)
    (heq1 : b * s.height 1 = K) (heq2 : c * s.height 2 = K)
    (hpos : 0 < ∑ j, s.excenterWeightsUnnorm signs j) :
    0 < ∑ j, m j ∧ (∀ j, s.excenterWeights signs j = m j / ∑ j, m j) ∧
      s.exradius signs = K / ∑ j, m j := by
  have hside : ∀ j, 0 < ![a, b, c] j ∧ ![a, b, c] j * s.height j = K := by
    intro j
    fin_cases j
    exacts [⟨ha_pos, hK.symm⟩, ⟨hb_pos, heq1⟩, ⟨hc_pos, heq2⟩]
  have hu : ∀ j, s.excenterWeightsUnnorm signs j = m j / K := by
    intro j
    rw [excenterWeightsUnnorm, hm j, ← (hside j).2]
    field_simp [(hside j).1.ne', (s.height_pos j).ne']
  have hsum : ∑ j, s.excenterWeightsUnnorm signs j = (∑ j, m j) / K := by
    simp only [hu, Finset.sum_div]
  have hm_pos : 0 < ∑ j, m j := by
    rw [hsum] at hpos
    exact (div_pos_iff_of_pos_right hK_pos).mp hpos
  have hinv_sum : (∑ j, s.excenterWeightsUnnorm signs j)⁻¹ = K / ∑ j, m j := by
    rw [hsum, inv_div]
  refine ⟨hm_pos, fun j => ?_, ?_⟩
  · simp only [excenterWeights, Pi.smul_apply, smul_eq_mul]
    rw [hinv_sum, hu j]
    field_simp
  · rw [exradius_eq_abs_inv_sum, hinv_sum, abs_of_pos (by positivity)]

private lemma incenter_weights (s : Triangle ℝ P)
    (a b c K ss : ℝ)
    (hK : K = a * s.height 0)
    (hss : ss = (a + b + c) / 2)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hK_pos : 0 < K)
    (heq1 : b * s.height 1 = K)
    (heq2 : c * s.height 2 = K) :
    (s.excenterWeights ∅ 0 = a / (2 * ss) ∧
     s.excenterWeights ∅ 1 = b / (2 * ss) ∧
     s.excenterWeights ∅ 2 = c / (2 * ss) ∧
     s.inradius = K / (2 * ss) ∧
     0 < ss) := by
  obtain ⟨hT, hw, hr⟩ := excenterWeights_eq_signed_sides s a b c K ∅ ![a, b, c]
    (by simp) hK ha_pos hb_pos hc_pos hK_pos heq1 heq2 s.sum_excenterWeightsUnnorm_empty_pos
  have hT_eq : ∑ j, ![a, b, c] j = 2 * ss := by
    rw [Fin.sum_univ_three, hss]
    simp
    ring
  rw [hT_eq] at hT hw hr
  exact ⟨hw 0, hw 1, hw 2, hr, by linarith⟩

private lemma ex0_weights (s : Triangle ℝ P)
    (a b c K : ℝ)
    (hK : K = a * s.height 0)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hK_pos : 0 < K)
    (heq1 : b * s.height 1 = K)
    (heq2 : c * s.height 2 = K) :
    (s.excenterWeights {0} 0 = -a / (b + c - a) ∧
     s.excenterWeights {0} 1 = b / (b + c - a) ∧
     s.excenterWeights {0} 2 = c / (b + c - a) ∧
     s.exradius {0} = K / (b + c - a) ∧
     0 < b + c - a) := by
  obtain ⟨hT, hw, hr⟩ := excenterWeights_eq_signed_sides s a b c K {0} ![-a, b, c]
    (by simp [Fin.forall_fin_succ]) hK ha_pos hb_pos hc_pos hK_pos heq1 heq2
    (s.sum_excenterWeightsUnnorm_singleton_pos 0)
  have hT_eq : ∑ j, ![-a, b, c] j = b + c - a := by
    rw [Fin.sum_univ_three]
    simp
    ring
  rw [hT_eq] at hT hw hr
  exact ⟨hw 0, hw 1, hw 2, hr, hT⟩

private lemma ex1_weights (s : Triangle ℝ P)
    (a b c K : ℝ)
    (hK : K = a * s.height 0)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hK_pos : 0 < K)
    (heq1 : b * s.height 1 = K)
    (heq2 : c * s.height 2 = K) :
    (s.excenterWeights {1} 0 = a / (c + a - b) ∧
     s.excenterWeights {1} 1 = -b / (c + a - b) ∧
     s.excenterWeights {1} 2 = c / (c + a - b) ∧
     s.exradius {1} = K / (c + a - b) ∧
     0 < c + a - b) := by
  obtain ⟨hT, hw, hr⟩ := excenterWeights_eq_signed_sides s a b c K {1} ![a, -b, c]
    (by simp [Fin.forall_fin_succ]) hK ha_pos hb_pos hc_pos hK_pos heq1 heq2
    (s.sum_excenterWeightsUnnorm_singleton_pos 1)
  have hT_eq : ∑ j, ![a, -b, c] j = c + a - b := by
    rw [Fin.sum_univ_three]
    simp
    ring
  rw [hT_eq] at hT hw hr
  exact ⟨hw 0, hw 1, hw 2, hr, hT⟩

private lemma ex2_weights (s : Triangle ℝ P)
    (a b c K : ℝ)
    (hK : K = a * s.height 0)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hc_pos : 0 < c)
    (hK_pos : 0 < K)
    (heq1 : b * s.height 1 = K)
    (heq2 : c * s.height 2 = K) :
    (s.excenterWeights {2} 0 = a / (a + b - c) ∧
     s.excenterWeights {2} 1 = b / (a + b - c) ∧
     s.excenterWeights {2} 2 = -c / (a + b - c) ∧
     s.exradius {2} = K / (a + b - c) ∧
     0 < a + b - c) := by
  obtain ⟨hT, hw, hr⟩ := excenterWeights_eq_signed_sides s a b c K {2} ![a, b, -c]
    (by simp [Fin.forall_fin_succ]) hK ha_pos hb_pos hc_pos hK_pos heq1 heq2
    (s.sum_excenterWeightsUnnorm_singleton_pos 2)
  have hT_eq : ∑ j, ![a, b, -c] j = a + b - c := by
    rw [Fin.sum_univ_three]
    simp
    ring
  rw [hT_eq] at hT hw hr
  exact ⟨hw 0, hw 1, hw 2, hr, hT⟩

end WantedAux

/-- **Feuerbach's theorem.** Let $T$ be a triangle in a two-dimensional Euclidean affine space,
with incircle $\omega$, nine-point circle $N$, and excircle $\omega_i$ opposite its $i$-th vertex
for each $i$. If $T$ is not equilateral, then there is a point $F$ at which $\omega$ is internally
tangent to $N$ (that is, $F$ lies on both circles and the center of $\omega$ lies on the segment
from the center of $N$ to $F$), and $F$ is the only common point of $\omega$ and $N$. For every
triangle $T$ and every $i$, the nine-point circle $N$ is externally tangent to $\omega_i$.

Proves `Wanted` entry `Feuerbach_theorem` (statement `feuerbach-s1`).

Source: K. W. Feuerbach, 1822; https://en.wikipedia.org/wiki/Feuerbach_point
-/
theorem Feuerbach_theorem {V P : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]
    [Fact (Module.finrank ℝ V = 2)] (s : Affine.Triangle ℝ P) :
    (¬ (dist (s.points 0) (s.points 1) = dist (s.points 1) (s.points 2) ∧
      dist (s.points 1) (s.points 2) = dist (s.points 2) (s.points 0)) →
    (∃ F, s.insphere.IsIntTangentAt s.ninePointCircle F ∧
      ∀ G, G ∈ s.insphere → G ∈ s.ninePointCircle → G = F)) ∧
      ∀ i, s.ninePointCircle.IsExtTangent (s.exsphere {i}) := by
  set a := dist (s.points 1) (s.points 2) with ha
  set b := dist (s.points 0) (s.points 2) with hb
  set c := dist (s.points 0) (s.points 1) with hc
  set K := a * s.height 0 with hK
  set D := 2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 - a ^ 4 - b ^ 4 - c ^ 4
    with hD
  set ss := (a + b + c) / 2 with hss
  set R := s.circumradius with hR
  have hinj := s.independent.injective
  have ha_pos : 0 < a := dist_pos.mpr (hinj.ne (by decide : (1 : Fin 3) ≠ 2))
  have hb_pos : 0 < b := dist_pos.mpr (hinj.ne (by decide : (0 : Fin 3) ≠ 2))
  have hc_pos : 0 < c := dist_pos.mpr (hinj.ne (by decide : (0 : Fin 3) ≠ 1))
  have hh0 : 0 < s.height 0 := s.height_pos 0
  have hK_pos : 0 < K := mul_pos ha_pos hh0
  have hR_pos : 0 < R := by rw [hR]; exact s.circumradius_pos
  have h0 := s.volume_eq_height_mul (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have h1 := s.volume_eq_height_mul (i₁ := 1) (i₂ := 0) (i₃ := 2)
    (by decide) (by decide) (by decide)
  have h2 := s.volume_eq_height_mul (i₁ := 2) (i₂ := 0) (i₃ := 1)
    (by decide) (by decide) (by decide)
  have hHeron := s.volume_sq_eq_mul_sub_mul_sub_mul_sub (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide)
  rw [← ha] at h0
  rw [← hb] at h1
  rw [← hc] at h2
  rw [← ha, ← hb, ← hc, h0] at hHeron
  have h4K2 : 4 * K ^ 2 = D := by
    rw [hK, hD]
    linear_combination 16 * hHeron
  have heq1 : b * s.height 1 = K := by
    rw [hK]
    linear_combination 2 * (h0 - h1)
  have heq2 : c * s.height 2 = K := by
    rw [hK]
    linear_combination 2 * (h0 - h2)
  have hRK : 2 * R * K = a * b * c := circumradius_mul_K s
  obtain ⟨hw_in0, hw_in1, hw_in2, hr_in, hss_pos⟩ :=
    incenter_weights s a b c K ss hK hss ha_pos hb_pos hc_pos hK_pos heq1 heq2
  obtain ⟨hw_ex00, hw_ex01, hw_ex02, hr_ex0, hbca_pos⟩ :=
    ex0_weights s a b c K hK ha_pos hb_pos hc_pos hK_pos heq1 heq2
  obtain ⟨hw_ex10, hw_ex11, hw_ex12, hr_ex1, hcab_pos⟩ :=
    ex1_weights s a b c K hK ha_pos hb_pos hc_pos hK_pos heq1 heq2
  obtain ⟨hw_ex20, hw_ex21, hw_ex22, hr_ex2, habc_pos⟩ :=
    ex2_weights s a b c K hK ha_pos hb_pos hc_pos hK_pos heq1 heq2
  have h2ss : 2 * ss = a + b + c := by rw [hss]; ring
  have hS_ne : (a + b + c) ≠ 0 := by
    have hpos : 0 < a + b + c := by linarith
    exact ne_of_gt hpos
  rw [hD] at h4K2
  have hw_sum_in := s.excenterExists_empty.sum_excenterWeights_eq_one
  have hdist_in := ninePoint_dist_sq s _ hw_sum_in
  rw [← s.incenter_eq_affineCombination] at hdist_in
  rw [hw_in0, hw_in1, hw_in2, ← hc, ← hb, ← ha, ← hR] at hdist_in
  rw [h2ss] at hdist_in
  have hrS : s.inradius = K / (a + b + c) := by rw [hr_in, h2ss]
  have h_sq_in : (dist s.ninePointCircle.center s.incenter) ^ 2 =
      (R / 2 - s.inradius) ^ 2 := by
    rw [hrS]
    field_simp at hdist_in ⊢
    linear_combination (1 / 4) * hdist_in + 2 * (a + b + c) * hRK - h4K2
  have h_sq_ex : ∀ i : Fin 3, (dist s.ninePointCircle.center (s.excenter {i})) ^ 2 =
      (R / 2 + s.exradius {i}) ^ 2 := by
    intro i
    have hdist := ninePoint_dist_sq s _ (s.excenterExists_singleton i).sum_excenterWeights_eq_one
    rw [← s.excenter_eq_affineCombination {i}, ← hc, ← hb, ← ha, ← hR] at hdist
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hdist ⊢
    on_goal 1 => rw [hw_ex00, hw_ex01, hw_ex02] at hdist; rw [hr_ex0]
    on_goal 2 => rw [hw_ex10, hw_ex11, hw_ex12] at hdist; rw [hr_ex1]
    on_goal 3 => rw [hw_ex20, hw_ex21, hw_ex22] at hdist; rw [hr_ex2]
    all_goals field_simp at hdist ⊢
    · linear_combination (1 / 4) * hdist - 2 * (b + c - a) * hRK - h4K2
    · linear_combination (1 / 4) * hdist - 2 * (c + a - b) * hRK - h4K2
    · linear_combination (1 / 4) * hdist - 2 * (a + b - c) * hRK - h4K2
  have : Nontrivial V :=
    Module.nontrivial_of_finrank_eq_succ (n := 1) (Fact.out : Module.finrank ℝ V = 2)
  have hRn : s.ninePointCircle.radius = R / 2 := by
    rw [s.ninePointCircle_radius, ← hR]
    norm_num
  constructor
  · intro h_neq
    have hcomm : dist (s.points 2) (s.points 0) = b := by rw [dist_comm, ← hb]
    rw [hcomm] at h_neq
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    have h_eq : R / 2 - s.inradius =
        ((b + c - a) / 2 * (((c + a - b) / 2 - (a + b - c) / 2) ^ 2) +
          (c + a - b) / 2 * (((a + b - c) / 2 - (b + c - a) / 2) ^ 2) +
          (a + b - c) / 2 * (((b + c - a) / 2 - (c + a - b) / 2) ^ 2)) / (4 * K) := by
      rw [hrS]
      field_simp
      linear_combination 8 * (a + b + c) * hRK - 8 * h4K2
    set x := (b + c - a) / 2 with hx_def
    set y := (c + a - b) / 2 with hy_def
    set z := (a + b - c) / 2 with hz_def
    have hx : 0 < x := by rw [hx_def]; linarith [hbca_pos]
    have hy : 0 < y := by rw [hy_def]; linarith [hcab_pos]
    have hz : 0 < z := by rw [hz_def]; linarith [habc_pos]
    have ha_def : a = y + z := by rw [hy_def, hz_def]; ring
    have hb_def : b = x + z := by rw [hx_def, hz_def]; ring
    have hc_def : c = x + y := by rw [hx_def, hy_def]; ring
    have h_sum_pos : 0 < x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by
      have t1_nonneg : 0 ≤ x * (y - z) ^ 2 := mul_nonneg (le_of_lt hx) (sq_nonneg _)
      have t2_nonneg : 0 ≤ y * (z - x) ^ 2 := mul_nonneg (le_of_lt hy) (sq_nonneg _)
      have t3_nonneg : 0 ≤ z * (x - y) ^ 2 := mul_nonneg (le_of_lt hz) (sq_nonneg _)
      have hsum_nonneg : 0 ≤ x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 := by
        positivity
      have hsum_ne : x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2 ≠ 0 := by
        intro h0
        rw [add_assoc] at h0
        have h23_nonneg : 0 ≤ y * (z - x) ^ 2 + z * (x - y) ^ 2 :=
          add_nonneg t2_nonneg t3_nonneg
        have h1 : x * (y - z) ^ 2 = 0 ∧ y * (z - x) ^ 2 + z * (x - y) ^ 2 = 0 :=
          (add_eq_zero_iff_of_nonneg t1_nonneg h23_nonneg).mp h0
        have h2 : y * (z - x) ^ 2 = 0 ∧ z * (x - y) ^ 2 = 0 :=
          (add_eq_zero_iff_of_nonneg t2_nonneg t3_nonneg).mp h1.2
        have hyz : (y - z) ^ 2 = 0 := by
          have hx_ne : x ≠ 0 := ne_of_gt hx
          exact (mul_eq_zero.mp h1.1).resolve_left hx_ne
        have hzx : (z - x) ^ 2 = 0 := by
          have hy_ne : y ≠ 0 := ne_of_gt hy
          exact (mul_eq_zero.mp h2.1).resolve_left hy_ne
        have hyz_eq : y = z := by
          have h : y - z = 0 := sq_eq_zero_iff.mp hyz
          linarith
        have hzx_eq : z = x := by
          have h : z - x = 0 := sq_eq_zero_iff.mp hzx
          linarith
        have hxy_eq : x = y := by linarith
        have ha_eq : a = b := by rw [ha_def, hb_def, hxy_eq, hyz_eq]
        have hc_eq : c = a := by rw [hc_def, ha_def, hxy_eq, hyz_eq]
        exact h_neq ⟨hc_eq, ha_eq⟩
      exact lt_of_le_of_ne' hsum_nonneg hsum_ne
    have h_Rr_pos : 0 < R / 2 - s.inradius := by
      rw [h_eq]
      have h4K_pos : 0 < 4 * K := by positivity
      have hsum_pos' : 0 < (b + c - a) / 2 * (((c + a - b) / 2 - (a + b - c) / 2) ^ 2) +
          (c + a - b) / 2 * (((a + b - c) / 2 - (b + c - a) / 2) ^ 2) +
          (a + b - c) / 2 * (((b + c - a) / 2 - (c + a - b) / 2) ^ 2) := by
        simp only [← hx_def, ← hy_def, ← hz_def]
        exact h_sum_pos
      exact div_pos hsum_pos' h4K_pos
    have h_dist_in : dist s.incenter s.ninePointCircle.center =
        R / 2 - s.inradius := by
      have h1 : 0 ≤ dist s.incenter s.ninePointCircle.center := dist_nonneg
      have h2 : 0 ≤ R / 2 - s.inradius := le_of_lt h_Rr_pos
      have hsq : (dist s.incenter s.ninePointCircle.center) ^ 2 =
          (R / 2 - s.inradius) ^ 2 := by
        rw [dist_comm]
        exact h_sq_in
      exact (sq_eq_sq₀ h1 h2).mp hsq
    have h_tangent : s.insphere.IsIntTangent s.ninePointCircle := by
      rw [EuclideanGeometry.Sphere.isIntTangent_iff_dist_center]
      refine ⟨?_, ?_, ?_⟩
      · simp only [s.insphere_center, s.insphere_radius, hRn]
        exact h_dist_in
      · rw [s.insphere_radius]
        exact le_of_lt s.inradius_pos
      · rw [hRn]
        positivity
    obtain ⟨F, hF⟩ := h_tangent
    refine ⟨F, hF, ?_⟩
    intro G hG_in hG_np
    have hG_in_dist : dist s.incenter G = s.inradius := by
      have h := EuclideanGeometry.mem_sphere'.mp hG_in
      rw [s.insphere_center, s.insphere_radius] at h
      exact h
    have hG_np_dist : dist s.ninePointCircle.center G = R / 2 := by
      have h := EuclideanGeometry.mem_sphere'.mp hG_np
      rw [hRn] at h
      exact h
    have hF_in_dist : dist s.incenter F = s.inradius := by
      have h := EuclideanGeometry.mem_sphere'.mp hF.mem_left
      rw [s.insphere_center, s.insphere_radius] at h
      exact h
    have hF_np_dist : dist s.ninePointCircle.center F = R / 2 := by
      have h := EuclideanGeometry.mem_sphere'.mp hF.mem_right
      rw [hRn] at h
      exact h
    set t := (R / 2 - s.inradius) / (R / 2) with ht_def
    have hR2_pos : 0 < R / 2 := by positivity
    have hR2_ne : (R / 2) ≠ 0 := ne_of_gt hR2_pos
    have hR_ne : R ≠ 0 := ne_of_gt hR_pos
    have ht_pos : 0 < t := by rw [ht_def]; exact div_pos h_Rr_pos hR2_pos
    have ht_ne : t ≠ 0 := ne_of_gt ht_pos
    have h_NI : dist s.ninePointCircle.center s.incenter = R / 2 - s.inradius := by
      rw [dist_comm]
      exact h_dist_in
    have h1G : dist s.ninePointCircle.center s.incenter =
        t * dist s.ninePointCircle.center G := by
      rw [h_NI, hG_np_dist, ht_def]
      exact (div_mul_cancel₀ _ hR2_ne).symm
    have h2G : dist s.incenter G = (1 - t) * dist s.ninePointCircle.center G := by
      rw [hG_in_dist, hG_np_dist, ht_def]
      field_simp
      ring
    have h1F : dist s.ninePointCircle.center s.incenter =
        t * dist s.ninePointCircle.center F := by
      rw [h_NI, hF_np_dist, ht_def]
      exact (div_mul_cancel₀ _ hR2_ne).symm
    have h2F : dist s.incenter F = (1 - t) * dist s.ninePointCircle.center F := by
      rw [hF_in_dist, hF_np_dist, ht_def]
      field_simp
      ring
    have hIG : s.incenter = AffineMap.lineMap s.ninePointCircle.center G t :=
      eq_lineMap_of_dist_eq_mul_of_dist_eq_mul h1G h2G
    have hIF : s.incenter = AffineMap.lineMap s.ninePointCircle.center F t :=
      eq_lineMap_of_dist_eq_mul_of_dist_eq_mul h1F h2F
    have h_eq : AffineMap.lineMap s.ninePointCircle.center G t =
        AffineMap.lineMap s.ninePointCircle.center F t := hIG.symm.trans hIF
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply] at h_eq
    have h_smul : t • (G -ᵥ s.ninePointCircle.center) =
        t • (F -ᵥ s.ninePointCircle.center) :=
      vadd_right_cancel _ h_eq
    have h_vsub : G -ᵥ s.ninePointCircle.center = F -ᵥ s.ninePointCircle.center :=
      (smul_right_injective V ht_ne) h_smul
    exact (vsub_left_injective _) h_vsub
  · intro i
    have hex_pos : 0 < s.exradius {i} := s.exradius_singleton_pos i
    have h_nonneg : 0 ≤ R / 2 + s.exradius {i} := by positivity
    have h_dist : dist s.ninePointCircle.center (s.excenter {i}) =
        R / 2 + s.exradius {i} :=
      (sq_eq_sq₀ dist_nonneg h_nonneg).mp (h_sq_ex i)
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center]
    refine ⟨?_, ?_, ?_⟩
    · simp only [s.exsphere_center, s.exsphere_radius, hRn]
      exact h_dist
    · rw [hRn]
      positivity
    · rw [s.exsphere_radius]
      exact le_of_lt hex_pos

end MetaMathlibExt
end
