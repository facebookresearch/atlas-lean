/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.LasserreGaps
import MathlibExt.Order.IncidenceAlgebra.MoebiusInversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex weights at the last two Lasserre levels

Möbius inversion on the Boolean lattice diagonalizes the moment form. At level `n - 1`
the missing monomial imposes one linear relation on the evaluations. Changing the signs
of alternating vertices turns this relation into a zero sum without changing any square.

For the two corollaries:

Source: Kurpisz, Leppänen and Mastrolilli, *On the hardest problem formulations for the 0/1
Lasserre hierarchy*, Math. Oper. Res. 42(1) (2017), doi:10.1287/moor.2016.0797; numbering and
pages of arXiv:1510.01891v1, Theorem 6 (pp. 7–8) and Theorem 11 (p. 11).
-/

namespace Cslib.Logic.LasserreGaps

open Finset IncidenceAlgebra MathlibExt.Order.IncidenceAlgebra.MoebiusInversion

variable {n m t : ℕ}

private noncomputable def weightedMoments (w : Vertex n → ℝ) : Moments n :=
  fun I ↦ ∑ J, w J * vertexMoments J I

/-- Dual Möbius inversion (`moebius_inversion_dual_iff`) gives signed vertex weights. -/
private theorem exists_weights (y : Moments n) : ∃ w, y = weightedMoments w := by
  let w : Vertex n → ℝ := fun I ↦ ∑ J ∈ Ici I, mu ℝ I J * y J
  have h := (moebius_inversion_dual_iff w y).mpr (fun _ ↦ rfl)
  refine ⟨w, funext fun I ↦ (h I).trans ?_⟩
  have hI : Ici I = univ.filter (fun J ↦ I ⊆ J) := by ext; simp
  simp [hI, sum_filter, weightedMoments, vertexMoments]

private theorem cubeValue_eq_sum (f : Vertex n → ℝ) (J : Vertex n) :
    cubeValue f J = ∑ I, f I * vertexMoments J I := by
  have h : J.powerset = univ.filter (fun I ↦ I ⊆ J) := by ext; simp
  simp [cubeValue, h, sum_filter, vertexMoments]

/-- In `moebius_inversion_iff`, the lower interval of a vertex is its powerset. -/
private theorem cubeValue_eq_iff (f v : Vertex n → ℝ) :
    cubeValue f = v ↔ ∀ I, f I = ∑ J ∈ Iic I, v J * mu ℝ J I := by
  rw [← moebius_inversion_iff, eq_comm, funext_iff]
  simp only [cubeValue, Iic_eq_powerset]

private theorem objective_eq (w f : Vertex n → ℝ) :
    ∑ I, f I * weightedMoments w I = ∑ J, w J * cubeValue f J := by
  simp_rw [weightedMoments, cubeValue_eq_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..

/-- Extend `Affine.shift_vertexMoments` by linearity to signed weights. -/
private theorem shift_weightedMoments (a : Affine n) (w : Vertex n → ℝ) :
    a.shift (weightedMoments w) = weightedMoments (fun J ↦ a.value J * w J) := by
  funext I
  simp only [Affine.shift, weightedMoments, mul_sum]
  rw [sum_comm (s := univ (α := Fin n)), ← sum_add_distrib]
  refine sum_congr rfl fun J _ ↦ ?_
  rw [mul_comm (a.value J), mul_assoc, ← Affine.shift_vertexMoments, Affine.shift, mul_add,
    mul_sum]
  congr 1
  · exact mul_left_comm ..
  · exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

/-- At the empty monomial `shift_weightedMoments` gives the weighted affine objective. -/
private theorem affine_objective_eq (a : Affine n) (w : Vertex n → ℝ) :
    a.shift (weightedMoments w) ∅ = ∑ J, w J * a.value J := by
  simp [shift_weightedMoments, weightedMoments, vertexMoments, mul_comm]

/-- Test the moment form on multilinear polynomials of degree at most `t`, using
`Matrix.posSemidef_iff_dotProduct_mulVec` and extension of their coefficients by zero. -/
private theorem momentForm_iff (w : Vertex n → ℝ) (t : ℕ) :
    (momentMatrix t (weightedMoments w)).PosSemidef ↔
      ∀ f : Vertex n → ℝ, (∀ I, t < I.card → f I = 0) →
        0 ≤ ∑ J, w J * cubeValue f J ^ 2 := by
  have hform (f : Vertex n → ℝ) (hf : ∀ I, t < I.card → f I = 0) :
      let x : Row n t → ℝ := fun I ↦ f I.val
      star x ⬝ᵥ (momentMatrix t (weightedMoments w)).mulVec x =
        ∑ J, w J * cubeValue f J ^ 2 := by
    have heval (J : Vertex n) : cubeValue f J =
        ∑ I : Row n t, f I.val * vertexMoments J I.val := by
      rw [cubeValue_eq_sum, ← sum_subtype (p := fun I : Vertex n ↦ I.card ≤ t)
        (univ.filter (fun I : Vertex n ↦ I.card ≤ t)) (by simp) (fun I ↦ f I * vertexMoments J I)]
      symm
      refine sum_filter_of_ne fun I _ h ↦ le_of_not_gt fun ht ↦ ?_
      exact h (by rw [hf I ht, zero_mul])
    simp only [star_trivial, Matrix.mulVec, dotProduct, momentMatrix, weightedMoments,
      heval, sq, sum_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun I _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun J _ ↦ sum_congr rfl fun K _ ↦ ?_
    by_cases hi : I.val ⊆ J <;> by_cases hk : K.val ⊆ J <;>
      simp [vertexMoments, union_subset_iff, hi, hk]
    ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm]
  constructor
  · rintro ⟨-, h⟩ f hf
    rw [← hform f hf]
    exact h _
  · intro h
    refine ⟨Matrix.IsSymm.ext fun I K ↦ congrArg (weightedMoments w) (union_comm _ _), ?_⟩
    intro x
    let f : Vertex n → ℝ := fun I ↦ if hi : I.card ≤ t then x ⟨I, hi⟩ else 0
    have hf : ∀ I, t < I.card → f I = 0 := fun _ hi ↦ dite_eq_right (not_le.mpr hi)
    have hx : (fun I : Row n t ↦ f I.val) = x := funext fun I ↦ dite_eq_left I.property
    have hz := h f hf
    rw [← hform f hf, hx] at hz
    exact hz

private theorem full_iff (w : Vertex n → ℝ) (ht : n ≤ t) :
    (momentMatrix t (weightedMoments w)).PosSemidef ↔ ∀ J, 0 ≤ w J := by
  rw [momentForm_iff]
  constructor
  · intro h K
    let v : Vertex n → ℝ := fun J ↦ if J = K then 1 else 0
    let f : Vertex n → ℝ := fun I ↦ ∑ J ∈ Iic I, v J * mu ℝ J I
    have he : cubeValue f = v := (cubeValue_eq_iff f v).mpr fun _ ↦ rfl
    have hbound (I : Vertex n) : I.card ≤ n := by simpa using I.card_le_univ
    have hz := h f fun I hi ↦ False.elim ((hbound I).trans ht |>.not_gt hi)
    simpa [he, v, ite_pow] using hz
  · exact fun h _ _ ↦ sum_nonneg fun J _ ↦ mul_nonneg (h J) (sq_nonneg _)

private noncomputable def parity (J : Vertex n) : ℝ := mu ℝ J univ

/-- By `mu_finset_of_subset`, every parity factor is a sign. -/
private theorem parity_sq (J : Vertex n) : parity J ^ 2 = 1 := by
  rw [parity, mu_finset_of_subset (subset_univ J), ← pow_mul, mul_comm, pow_mul, neg_one_sq,
    one_pow]

/-- `moebius_inversion_iff` at the full vertex recovers the full-degree coefficient. -/
private theorem top_coefficient (f : Vertex n → ℝ) :
    f univ = ∑ J, cubeValue f J * parity J := by
  simpa only [Iic_eq_powerset, powerset_univ, parity] using
    (cubeValue_eq_iff f _).mp rfl univ

private def Balanced (z : Vertex n → ℝ) : Prop :=
  ∀ b : Vertex n → ℝ, (∑ J, b J) = 0 → 0 ≤ ∑ J, z J * b J ^ 2

private theorem penultimate_iff (hn : 0 < n) (w : Vertex n → ℝ) :
    (momentMatrix (n - 1) (weightedMoments w)).PosSemidef ↔ Balanced w := by
  rw [momentForm_iff]
  constructor
  · intro h b hb
    let v : Vertex n → ℝ := fun J ↦ b J * parity J
    let f : Vertex n → ℝ := fun I ↦ ∑ J ∈ Iic I, v J * mu ℝ J I
    have he : cubeValue f = v := (cubeValue_eq_iff f v).mpr fun _ ↦ rfl
    have hf (I : Vertex n) (hi : n - 1 < I.card) : f I = 0 := by
      have hI : I = univ := eq_of_subset_of_card_le (subset_univ I) (by simp; omega)
      rw [hI, top_coefficient f, he]
      simpa only [v, mul_assoc, ← sq, parity_sq, mul_one] using hb
    simpa only [he, v, mul_pow, parity_sq, mul_one] using h f hf
  · intro h f hf
    have hz := hf univ (by simp; omega)
    rw [top_coefficient f] at hz
    simpa only [mul_pow, parity_sq, mul_one] using h (fun J ↦ cubeValue f J * parity J) hz

private theorem pair_nonneg {z : Vertex n → ℝ} (hz : Balanced z) {I K : Vertex n}
    (hne : I ≠ K) : 0 ≤ z I + z K := by
  let b : Vertex n → ℝ := fun J ↦ (if J = I then 1 else 0) - (if J = K then 1 else 0)
  have hb := hz b (by simp [b, sum_sub_distrib])
  have he (J : Vertex n) : z J * b J ^ 2 =
      (if J = I then z J else 0) + (if J = K then z J else 0) := by
    by_cases hi : J = I
    · subst J
      simp [b, hne]
    · by_cases hk : J = K <;> simp [b, hi, hk, hne.symm]
  simpa only [he, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte] using hb

/-- A negative diagonal entry forces strict positivity elsewhere. Completing the square
in the direction of the reciprocal vector then tests the remaining scalar condition. -/
private theorem reciprocal_iff {z : Vertex n → ℝ} {K : Vertex n} (hK : z K < 0) :
    Balanced z ↔ (∀ J, J ≠ K → 0 < z J) ∧ (∑ J, (z J)⁻¹) ≤ 0 := by
  have shift (hp : ∀ J, J ≠ K → 0 < z J) (b : Vertex n → ℝ) (hb : ∑ J, b J = 0) (c : ℝ) :
      ∑ J, z J * (b J - c * (z J)⁻¹) ^ 2 =
        (∑ J, z J * b J ^ 2) + c ^ 2 * ∑ J, (z J)⁻¹ := by
    have term (J : Vertex n) : z J * (b J - c * (z J)⁻¹) ^ 2 =
        z J * b J ^ 2 - 2 * c * b J + c ^ 2 * (z J)⁻¹ := by
      have hne : z J ≠ 0 := by
        rcases eq_or_ne J K with rfl | h
        · exact hK.ne
        · exact (hp J h).ne'
      field_simp
      ring
    simp_rw [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, hb, mul_zero, sub_zero]
  constructor
  · intro hz
    have hp (J : Vertex n) (h : J ≠ K) : 0 < z J := by linarith [pair_nonneg hz h]
    refine ⟨hp, ?_⟩
    -- Subtract the total at the exceptional vertex to make the reciprocal vector sum to zero.
    let b : Vertex n → ℝ := fun J ↦ (z J)⁻¹ - if J = K then ∑ I, (z I)⁻¹ else 0
    have hb : ∑ J, b J = 0 := by simp [b, sum_sub_distrib]
    have hs : ∑ J, z J * (b J - 1 * (z J)⁻¹) ^ 2 ≤ 0 := by
      refine sum_nonpos fun J _ ↦ ?_
      rcases eq_or_ne J K with rfl | h
      · exact mul_nonpos_of_nonpos_of_nonneg hK.le (sq_nonneg _)
      · simp [b, h]
    rw [shift hp b hb, one_pow, one_mul] at hs
    exact le_of_add_le_of_nonneg_right hs (hz b hb)
  · rintro ⟨hp, hs⟩ b hb
    -- Choose the shift to cancel the only negative term.
    let c := b K * z K
    have hq : 0 ≤ ∑ J, z J * (b J - c * (z J)⁻¹) ^ 2 := by
      refine sum_nonneg fun J _ ↦ ?_
      rcases eq_or_ne J K with rfl | h
      · simp [c, hK.ne]
      · exact mul_nonneg (hp J h).le (sq_nonneg _)
    rw [shift hp b hb] at hq
    exact hq.trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hs))

private theorem positive_weights {w : Vertex n → ℝ} {f : Affine n} {g : Fin m → Affine n}
    (hw : ∀ J, 0 ≤ w J) (hs : (∑ J, w J) = 1)
    (hg : ∀ j, Balanced (fun J ↦ (g j).value J * w J))
    (hfeas : ∃ I, ∀ j, 0 ≤ (g j).value I)
    (hlt : ∀ I, (∀ j, 0 ≤ (g j).value I) → (∑ J, w J * f.value J) < f.value I) :
    ∀ J, 0 < w J := by
  classical
  let F := univ.filter (fun I ↦ ∀ j, 0 ≤ (g j).value I)
  obtain ⟨I, hI, hmin⟩ := F.exists_min_image f.value (by simpa [F, Finset.Nonempty] using hfeas)
  have hlt' : (∑ J, w J * f.value J) < ∑ J, w J * f.value I := by
    rw [← sum_mul, hs, one_mul]
    exact hlt I (mem_filter.mp hI).2
  -- Some positive mass beats the best feasible cost, so it violates a constraint.
  obtain ⟨K, -, hK⟩ := exists_lt_of_sum_lt hlt'
  have hwK : 0 < w K := (hw K).lt_of_ne fun h ↦ by simp [← h] at hK
  have hbad : ¬ ∀ j, 0 ≤ (g j).value K := fun h ↦
    (lt_of_mul_lt_mul_left hK (hw K)).not_ge (hmin K (mem_filter.mpr ⟨mem_univ K, h⟩))
  obtain ⟨j, hj⟩ := not_forall.mp hbad
  have hneg := mul_neg_of_neg_of_pos (lt_of_not_ge hj) hwK
  have hp := ((reciprocal_iff (z := fun J ↦ (g j).value J * w J) (K := K) hneg).mp (hg j)).1
  intro J
  rcases eq_or_ne J K with rfl | h
  · exact hwK
  · exact (hw J).lt_of_ne fun he ↦ (hp J h).ne (by simp [← he])

private theorem gap_iff (hn : 0 < n) (hm : 0 < m) (f : Affine n) (g : Fin m → Affine n)
    (hnonred : ∀ j, ∃ I, (g j).value I < 0) :
    LinearGap (n - 1) f g ↔ (∃ I, ∀ j, 0 ≤ (g j).value I) ∧ WeightCriterion f g := by
  have ht : n ≤ n - 1 + (if m = 0 then 0 else 1) := by rw [ite_eq_right hm.ne']; omega
  constructor
  · rintro ⟨-, hfeas, y, hy, hlt⟩
    obtain ⟨w, rfl⟩ := exists_weights y
    obtain ⟨hs, hw, hg⟩ := hy
    rw [full_iff w ht] at hw
    simp only [shift_weightedMoments, penultimate_iff hn] at hg
    simp only [affine_objective_eq] at hlt
    have hs' : ∑ J, w J = 1 := by simpa [weightedMoments, vertexMoments] using hs
    have hp := positive_weights hw hs' hg hfeas hlt
    refine ⟨hfeas, w, hp, hs', fun j ↦ ?_, hlt⟩
    obtain ⟨K, hK⟩ := hnonred j
    have hneg := mul_neg_of_neg_of_pos hK (hp K)
    have hc := (reciprocal_iff (z := fun J ↦ (g j).value J * w J) (K := K) hneg).mp (hg j)
    exact ⟨⟨K, hneg, hc.1⟩, hc.2⟩
  · rintro ⟨hfeas, w, hw, hs, hg, hlt⟩
    refine ⟨fun _ h ↦ (hm.ne' h).elim, hfeas, weightedMoments w, ⟨?_, ?_, ?_⟩, ?_⟩
    · simpa [weightedMoments, vertexMoments] using hs
    · exact (full_iff w ht).mpr fun J ↦ (hw J).le
    · intro j
      obtain ⟨⟨K, hK, hp⟩, hr⟩ := hg j
      rw [shift_weightedMoments, penultimate_iff hn]
      exact (reciprocal_iff (K := K) hK).mpr ⟨hp, hr⟩
    · simpa only [affine_objective_eq] using hlt

private theorem degree_of_gap (hn : 0 < n) (f : Vertex n → ℝ)
    (hgap : UnconstrainedGap (n - 1) f) : f univ ≠ 0 := by
  intro htop
  obtain ⟨-, y, hs, hw, hlt⟩ := hgap
  obtain ⟨w, rfl⟩ := exists_weights y
  rw [penultimate_iff hn] at hw
  have hs' : ∑ J, w J = 1 := by simpa [weightedMoments, vertexMoments] using hs
  obtain ⟨I, -, hmin⟩ := univ.exists_min_image (cubeValue f) univ_nonempty
  let a := fun J ↦ cubeValue f J - cubeValue f I
  have ha (J) : 0 ≤ a J := sub_nonneg.mpr (hmin J (mem_univ J))
  have hneg : ∑ J, w J * a J < 0 := by
    simp only [a, mul_sub, sum_sub_distrib, ← sum_mul, hs', one_mul, sub_neg]
    rw [← objective_eq]
    exact hlt I
  obtain ⟨K, hK⟩ : ∃ K, w K < 0 := by
    by_contra! h
    exact hneg.not_ge (sum_nonneg fun J _ ↦ mul_nonneg (h J) (ha J))
  -- Subtracting a constant does not change the nonempty top coefficient.
  have hsign : ∑ J : Vertex n, parity J = 0 := by
    let _ : NeZero n := ⟨hn.ne'⟩
    have h := sum_Icc_mu_left (𝕜 := ℝ) (⊥ : Vertex n) ⊤
    rw [Icc_bot_top, ite_eq_right bot_ne_top] at h
    exact h
  have hzero : ∑ J, a J * parity J = 0 := by
    simp only [a, sub_mul, sum_sub_distrib, ← mul_sum, hsign, mul_zero, sub_zero,
      ← top_coefficient, htop]
  -- Correct the negative weight by a multiple of parity, invisible to this objective.
  let c := w K * parity K
  have hpos (J) : 0 ≤ w J - c * parity J := by
    rcases eq_or_ne J K with rfl | h
    · simp [c, mul_assoc, ← sq, parity_sq]
    · have hpair := pair_nonneg hw h
      have he : (parity K * parity J) ^ 2 = 1 := by rw [mul_pow, parity_sq, parity_sq, one_mul]
      dsimp only [c]
      rw [mul_assoc]
      rcases sq_eq_one_iff.mp he with he | he <;> rw [he] <;> linarith
  have hsum := sum_nonneg (s := univ) fun J _ ↦ mul_nonneg (hpos J) (ha J)
  have hcorr : ∑ J, c * parity J * a J = 0 := by
    simp_rw [mul_assoc, mul_comm (parity _) (a _), ← mul_sum, hzero, mul_zero]
  simp only [sub_mul, sum_sub_distrib, hcorr, sub_zero] at hsum
  exact hneg.not_ge hsum

/-- For `n > 0`, every feasible level-`n` moment vector for any number of affine constraints
is a probability mixture of evaluations at feasible vertices. At level `n - 1`, for an affine
objective with a positive number of affine constraints, a feasible vertex, and a violation of
each constraint somewhere on the cube, a strict gap is equivalent to `WeightCriterion`:
positive weights summing to one beat every feasible vertex in weighted objective value and,
for each constraint, the products of its values with these weights have one negative entry,
all others positive, and nonpositive sum of reciprocals. A strict gap therefore forces every
constraint to be single vertex cutting. For an unconstrained multilinear objective at level
`n - 1`, a strict gap forces a nonzero full-degree coefficient, without normalization of the
vertex values. -/
public theorem level_n_minus_one_gap_criteria {n : ℕ} (hn : 0 < n) :
    (∀ (m : ℕ) (g : Fin m → Affine n) (y : Moments n), ConstrainedFeasible n g y →
      ∃ w : Vertex n → ℝ, (∀ J, 0 ≤ w J) ∧ (∑ J, w J) = 1 ∧
        (∀ J, 0 < w J → ∀ j, 0 ≤ (g j).value J) ∧
        ∀ I, y I = ∑ J, w J * vertexMoments J I) ∧
      (∀ (m : ℕ), 0 < m → ∀ (f : Affine n) (g : Fin m → Affine n),
        (∃ J, ∀ j, 0 ≤ (g j).value J) → (∀ j, ∃ J, (g j).value J < 0) →
        ((LinearGap (n - 1) f g ↔ WeightCriterion f g) ∧
          (LinearGap (n - 1) f g → ∀ j, SingleVertexCutting (g j)))) ∧
      ∀ f : Vertex n → ℝ, UnconstrainedGap (n - 1) f → f Finset.univ ≠ 0 := by
  refine ⟨?_, ?_, degree_of_gap hn⟩
  · intro m g y hy
    obtain ⟨w, rfl⟩ := exists_weights y
    obtain ⟨hs, hw, hg⟩ := hy
    refine ⟨w, (full_iff w (Nat.le_add_right _ _)).mp hw, ?_, ?_, fun _ ↦ rfl⟩
    · simpa [weightedMoments, vertexMoments] using hs
    · intro J hJ j
      have hj := hg j
      rw [shift_weightedMoments, full_iff _ le_rfl] at hj
      exact nonneg_of_mul_nonneg_left (hj J) hJ
  · intro m hm f g hf hg
    have h := (gap_iff hn hm f g hg).trans (and_iff_right hf)
    exact ⟨h, fun hgap ↦ (h.mp hgap).singleVertexCutting⟩

/-- Theorem 6 of Kurpisz, Leppänen and Mastrolilli, Math. Oper. Res. 42(1) (2017), numbered as
in arXiv:1510.01891v1. For `0 < n` variables
and `0 < m` affine constraints, a feasible vertex, and no constraint valid on the whole cube,
there is a strict gap at level `n−1`, `LinearGap (n - 1) f g`, exactly when
`WeightCriterion f g` holds. -/
public theorem linearGap_iff_weightCriterion {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (f : Affine n) (g : Fin m → Affine n) (hfeas : ∃ I, ∀ j, 0 ≤ (g j).value I)
    (hnonred : ∀ j, ∃ I, (g j).value I < 0) :
    LinearGap (n - 1) f g ↔ WeightCriterion f g :=
  ((level_n_minus_one_gap_criteria hn).2.1 m hm f g hfeas hnonred).1

-- The normalized statement keeps its three range hypotheses. The proof uses only the gap.
/-- Theorem 11 of Kurpisz, Leppänen and Mastrolilli, Math. Oper. Res. 42(1) (2017), numbered as
in arXiv:1510.01891v1, with the normalization of its §4.3. For `0 < n`
variables, an unconstrained multilinear objective whose vertex values lie in `[0, 1]` and attain
both `0` and `1`, and that has a strict gap at level `n−1`, has full degree: the coefficient of
the product of all variables is nonzero. -/
public theorem fullDegree_of_unconstrainedGap {n : ℕ} (hn : 0 < n) (f : Vertex n → ℝ)
    (hbound : ∀ J, 0 ≤ cubeValue f J ∧ cubeValue f J ≤ 1)
    (hzero : ∃ J, cubeValue f J = 0) (hone : ∃ J, cubeValue f J = 1)
    (hgap : UnconstrainedGap (n - 1) f) : f Finset.univ ≠ 0 := by
  have _normalization := And.intro hbound (And.intro hzero hone)
  exact (level_n_minus_one_gap_criteria hn).2.2 f hgap

end Cslib.Logic.LasserreGaps
