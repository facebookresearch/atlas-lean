/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.CommonAngleAtGerzonBound

open scoped RealInnerProductSpace

namespace MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted.EquiangularLinesFixedAngle.Tests

-- Exact signature check.
example :
    ∀ d : ℕ, 2 ≤ d → ∀ α : ℝ, α ∈ Set.Ico 0 1 → ∀ E : EquiangularLines α d,
      E.carrier.ncard = d * (d + 1) / 2 →
        E.carrier.Pairwise fun v w => |⟪v, w⟫| = 1 / Real.sqrt ((d : ℝ) + 2) :=
  EquiangularLines.common_angle_at_gerzon_bound

private noncomputable def mkVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

private noncomputable def mkVec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

-- Boundary case d = 2, n = 3: three lines at 60 degrees in R^2 satisfy |<v, w>| = 1 / sqrt(4).
example :
    let v0 : EuclideanSpace ℝ (Fin 2) := mkVec2 1 0
    let v1 : EuclideanSpace ℝ (Fin 2) := mkVec2 (1 / 2) (Real.sqrt 3 / 2)
    let v2 : EuclideanSpace ℝ (Fin 2) := mkVec2 (-1 / 2) (Real.sqrt 3 / 2)
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {v0, v1, v2}
    S.Pairwise fun v w => |⟪v, w⟫| = 1 / Real.sqrt ((2 : ℝ) + 2) := by
  intro v0 v1 v2 S
  have hinner : ∀ a b c d : ℝ, ⟪mkVec2 a b, mkVec2 c d⟫ = a * c + b * d := by
    intro a b c d
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [mkVec2, dotProduct, Fin.sum_univ_two, mul_comm]
  have hnorm : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 → ‖mkVec2 a b‖ = 1 := by
    intro a b h
    have hsq : ‖mkVec2 a b‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, hinner]
      linarith
    nlinarith [norm_nonneg (mkVec2 a b)]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv0 : ‖v0‖ = 1 := hnorm 1 0 (by norm_num)
  have hv1 : ‖v1‖ = 1 := hnorm (1 / 2) (Real.sqrt 3 / 2) (by nlinarith)
  have hv2 : ‖v2‖ = 1 := hnorm (-1 / 2) (Real.sqrt 3 / 2) (by nlinarith)
  have h01 : ⟪v0, v1⟫ = 1 / 2 := by rw [hinner]; ring
  have h02 : ⟪v0, v2⟫ = -1 / 2 := by rw [hinner]; ring
  have h12 : ⟪v1, v2⟫ = 1 / 2 := by rw [hinner]; nlinarith
  have hne01 : v0 ≠ v1 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp [v0, v1, mkVec2] at this
  have hne02 : v0 ≠ v2 := by
    intro h
    have : (1 : ℝ) = -1 / 2 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
      simpa [v0, v2, mkVec2] using this
    norm_num at this
  have hne12 : v1 ≠ v2 := by
    intro h
    have : (1 / 2 : ℝ) = -1 / 2 := by
      have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
      simpa [v1, v2, mkVec2] using this
    norm_num at this
  let E : EquiangularLines (1 / 2) 2 := {
    carrier := S
    norm := by
      rintro x (rfl | rfl | rfl)
      · exact hv0
      · exact hv1
      · exact hv2
    angle := by
      rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hxy
      · exact (hxy rfl).elim
      · rw [h01]; norm_num
      · rw [h02]; norm_num
      · rw [real_inner_comm, h01]; norm_num
      · exact (hxy rfl).elim
      · rw [h12]; norm_num
      · rw [real_inner_comm, h02]; norm_num
      · rw [real_inner_comm, h12]; norm_num
      · exact (hxy rfl).elim
  }
  have hcard : E.carrier.ncard = 2 * (2 + 1) / 2 := by
    show ({v0, v1, v2} : Set _).ncard = 3
    rw [Set.ncard_insert_of_notMem (by simp [hne01, hne02]),
      Set.ncard_insert_of_notMem (by simp [hne12]), Set.ncard_singleton]
  exact EquiangularLines.common_angle_at_gerzon_bound 2 (by decide) (1 / 2)
    ⟨by norm_num, by norm_num⟩ E hcard

-- Sharpness: fewer than d(d+1)/2 lines in R^2 can achieve a different angle (orthogonal basis).
example :
    let e0 : EuclideanSpace ℝ (Fin 2) := mkVec2 1 0
    let e1 : EuclideanSpace ℝ (Fin 2) := mkVec2 0 1
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {e0, e1}
    ∃ E : EquiangularLines 0 2, E.carrier = S ∧ E.carrier.ncard = 2 ∧
      |⟪e0, e1⟫| ≠ 1 / Real.sqrt ((2 : ℝ) + 2) := by
  intro e0 e1 S
  have hinner : ∀ a b c d : ℝ, ⟪mkVec2 a b, mkVec2 c d⟫ = a * c + b * d := by
    intro a b c d
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [mkVec2, dotProduct, Fin.sum_univ_two, mul_comm]
  have h01 : ⟪e0, e1⟫ = 0 := by rw [hinner]; ring
  have hne : e0 ≠ e1 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
    simp [e0, e1, mkVec2] at this
  let E : EquiangularLines 0 2 := {
    carrier := S
    norm := by
      rintro x (rfl | rfl)
      · have hsq : ‖e0‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hinner]; norm_num
        nlinarith [norm_nonneg e0]
      · have hsq : ‖e1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hinner]; norm_num
        nlinarith [norm_nonneg e1]
    angle := by
      rintro x (rfl | rfl) y (rfl | rfl) hxy
      · exact (hxy rfl).elim
      · rw [h01]; simp
      · rw [real_inner_comm, h01]; simp
      · exact (hxy rfl).elim
  }
  refine ⟨E, rfl, ?_, ?_⟩
  · show ({e0, e1} : Set _).ncard = 2
    rw [Set.ncard_insert_of_notMem (by simp [hne]), Set.ncard_singleton]
  · rw [h01, abs_zero]
    positivity

-- Non-trivial d = 3, n = 6: the six diagonals of a regular icosahedron satisfy
-- |<v, w>| = 1 / sqrt(5) with mixed positive and negative inner products.
example :
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    let c : ℝ := 1 / Real.sqrt (1 + φ ^ 2)
    let w : Fin 6 → EuclideanSpace ℝ (Fin 3)
      | 0 => mkVec3 0 c (c * φ)
      | 1 => mkVec3 0 (-c) (c * φ)
      | 2 => mkVec3 c (c * φ) 0
      | 3 => mkVec3 (-c) (c * φ) 0
      | 4 => mkVec3 (c * φ) 0 c
      | 5 => mkVec3 (c * φ) 0 (-c)
    (Set.range w).Pairwise fun u v => |⟪u, v⟫| = 1 / Real.sqrt ((3 : ℝ) + 2) := by
  intro φ c w
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_sq : φ ^ 2 = φ + 1 := by dsimp only [φ]; nlinarith
  have hφ_pos : 0 < φ := by dsimp only [φ]; positivity
  have hdenom_pos : 0 < 1 + φ ^ 2 := by positivity
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_sq : c ^ 2 = 1 / (1 + φ ^ 2) := by
    dsimp only [c]
    rw [div_pow, one_pow, Real.sq_sqrt hdenom_pos.le]
  have hnorm_sum : c ^ 2 + (c * φ) ^ 2 = 1 := by
    have h := hc_sq
    field_simp at h
    nlinarith [h]
  have hinner : ∀ a1 a2 a3 b1 b2 b3 : ℝ,
      ⟪mkVec3 a1 a2 a3, mkVec3 b1 b2 b3⟫ = a1 * b1 + a2 * b2 + a3 * b3 := by
    intro a1 a2 a3 b1 b2 b3
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [mkVec3, dotProduct, Fin.sum_univ_three, mul_comm]
  have hcφ_abs : c ^ 2 * φ = 1 / Real.sqrt 5 := by
    have h1 : (c ^ 2 * φ) ^ 2 = 1 / 5 := by
      rw [mul_pow, hc_sq]
      field_simp
      nlinarith [hφ_sq]
    have hnn : 0 ≤ c ^ 2 * φ := by positivity
    rw [← Real.sqrt_sq hnn, h1, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
  have hnorm_w : ∀ i : Fin 6, ‖w i‖ = 1 := by
    intro i
    have hsq : ‖w i‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      fin_cases i <;>
        (dsimp only [w]; rw [hinner]; nlinarith [hnorm_sum])
    nlinarith [norm_nonneg (w i)]
  have hpair : ∀ i j : Fin 6, i ≠ j → |⟪w i, w j⟫| = c ^ 2 * φ := by
    intro i j hij
    have hpos : 0 < c ^ 2 * φ := by positivity
    have hgoal : ∀ x : ℝ, (x = c ^ 2 * φ ∨ x = -(c ^ 2 * φ)) → |x| = c ^ 2 * φ := by
      rintro x (rfl | rfl) <;> simp [abs_of_pos hpos]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | (dsimp only [w]; rw [hinner]; apply hgoal;
         first
         | (left; ring; done)
         | (right; ring; done)
         | (left; linear_combination c ^ 2 * hφ_sq))
  have hinj : Function.Injective w := by
    intro i j hij
    by_contra hne
    have h1 : |⟪w i, w j⟫| = c ^ 2 * φ := hpair i j hne
    have h2 : |⟪w i, w j⟫| = 1 := by
      rw [hij, real_inner_self_eq_norm_sq, hnorm_w j, one_pow, abs_one]
    have hlt : c ^ 2 * φ < 1 := by
      rw [hcφ_abs]
      have : (1 : ℝ) < Real.sqrt 5 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact (div_lt_one (by positivity)).mpr this
    linarith
  let E : EquiangularLines (c ^ 2 * φ) 3 := {
    carrier := Set.range w
    norm := by rintro _ ⟨i, rfl⟩; exact hnorm_w i
    angle := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
      exact hpair i j (fun h => hne (congrArg w h))
  }
  have hcard : E.carrier.ncard = 3 * (3 + 1) / 2 := by
    show (Set.range w).ncard = 6
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin]
  have hlt1 : c ^ 2 * φ < 1 := by
    rw [hcφ_abs]
    have : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact (div_lt_one (by positivity)).mpr this
  exact EquiangularLines.common_angle_at_gerzon_bound 3 (by decide) (c ^ 2 * φ)
    ⟨by positivity, hlt1⟩ E hcard

end MathlibExt.Combinatorics.EquiangularLinesFixedAngleWanted.EquiangularLinesFixedAngle.Tests
