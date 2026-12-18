/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Digraph.AlonBoppana

/-! Spectral API tests on small digraphs, with boundary and hypothesis checks for the order bound. -/

open scoped InnerProductSpace

set_option linter.privateModule false

namespace Digraph.AlonBoppanaTests

private abbrev D : Digraph Bool := ⊤

private abbrev oneArc : Digraph Bool := Digraph.mk' (fun v w => v && !w)

private instance : DecidableRel oneArc.Adj :=
  fun v w => inferInstanceAs (Decidable ((v && !w) = true))

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem oneArc_direction : oneArc.adjMatrix ℕ true false = 1 ∧
    oneArc.adjMatrix ℕ false true = 0 := by
  decide

set_option maxHeartbeats 100000 in
-- Bound simplification of the concrete complex-valued entries.
private theorem oneArc_complex_direction : oneArc.adjMatrix ℂ true false = 1 ∧
    oneArc.adjMatrix ℂ false true = 0 := by
  simp [oneArc]

set_option maxHeartbeats 100000 in
-- Bound elaboration of the cast on an asymmetric graph.
private theorem oneArc_cast (v w : Bool) :
    (oneArc.adjMatrix ℕ v w : ℂ) = oneArc.adjMatrix ℂ v w :=
  natCast_adjMatrix_apply oneArc v w

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem adjMatrix_true_false : D.adjMatrix ℕ true false = 1 := by decide

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem adjMatrix_bot_true_false : (⊥ : Digraph Bool).adjMatrix ℕ true false = 0 := by
  rw [Digraph.adjMatrix_apply]
  rfl

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem regular : D.IsRegularOfDegree 2 :=
  (isRegularOfDegree_iff D 2).mpr (by decide)

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem not_regular_one : ¬ D.IsRegularOfDegree 1 := by
  intro h
  have hrow := ((isRegularOfDegree_iff D 1).mp h).1 true
  change 2 = 1 at hrow
  exact (by decide : (2 : ℕ) ≠ 1) hrow

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem diag_pow_one : 0 < (D.adjMatrix ℕ ^ 1) true true := by
  rw [pow_one]
  decide

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem period : D.HasPeriod 1 := by
  refine (hasPeriod_iff D 1).mpr fun d => ⟨?_, ?_⟩
  · intro hd _ l _
    exact hd.trans (one_dvd l)
  · intro h
    exact h true 1 diag_pow_one

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem not_period_two : ¬ D.HasPeriod 2 := by
  intro h
  have hbad := ((hasPeriod_iff D 2).mp h 2).mp (dvd_refl 2) true 1 diag_pow_one
  exact (by decide : ¬ 2 ∣ 1) hbad

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem connected : D.toSimpleGraphInclusive.Connected := by
  rw [Digraph.toSimpleGraphInclusive_top]
  exact SimpleGraph.connected_top_iff.mpr ⟨true⟩

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem rnormal : D.IsRNormal 2 := by
  refine (isRNormal_iff D 2).mpr ⟨1, fun _ => ⊤, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [finrank_top, finrank_euclideanSpace]
    decide
  · simp
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro _ _ _
    exact Submodule.mem_top

private abbrev ones : EuclideanSpace ℂ Bool := WithLp.toLp _ fun _ => 1

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem ones_eigenvector : D.adjOperator ones = (2 : ℂ) • ones := by
  apply PiLp.ext
  intro v
  rw [adjOperator_apply]
  simp

set_option maxHeartbeats 100000 in
-- Bound the check of the eigenvector at the endpoints of a concrete arc.
private theorem ones_on_arc : ones false = ((2 : ℂ) / 2) * ones true :=
  eigenvector_apply_of_adj D (by decide) regular (by norm_num) ones_eigenvector
    (show D.Adj true false from trivial)

set_option maxHeartbeats 100000 in
-- Bound the coordinate check on the constant vector.
private theorem ones_ne_zero : ones ≠ 0 := by
  intro h
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (congrArg (fun x : EuclideanSpace ℂ Bool => x true) h)

set_option maxHeartbeats 100000 in
-- Bound elaboration of the adjoint eigenvector identity.
private theorem ones_adjoint : D.adjOperator.adjoint ones = (starRingEnd ℂ 2) • ones :=
  adjoint_apply_of_peripheral_eigenvector D (by decide) regular (by norm_num) ones_eigenvector

set_option maxHeartbeats 100000 in
-- Bound elaboration of the peripheral vanishing test.
private theorem peripheral_zero_at_true (x : EuclideanSpace ℂ Bool)
    (hx : D.adjOperator x = (2 : ℂ) • x) (h : x true = 0) : x = 0 :=
  eq_zero_of_peripheral_eigenvector_apply_eq_zero D (by decide) regular connected (by norm_num) hx h

set_option maxHeartbeats 100000 in
-- Bound elaboration of the eigenspace test.
private theorem peripheral_multiple_of_ones (x : EuclideanSpace ℂ Bool)
    (hx : D.adjOperator x = (2 : ℂ) • x) : ∃ c : ℂ, x = c • ones :=
  exists_smul_eq_of_peripheral_eigenvectors D (by decide) regular connected (by norm_num)
    ones_eigenvector hx ones_ne_zero

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem adjOperator_zero_of_mem_nontrivial (x : EuclideanSpace ℂ Bool)
    (hx : x ∈ D.nontrivialSpace 2) : D.adjOperator x = 0 := by
  have horth := (mem_nontrivialSpace_iff D 2 x).mp hx 2 (by norm_num) ones ones_eigenvector
  apply PiLp.ext
  intro v
  rw [adjOperator_apply]
  have h (w : Bool) : D.adjMatrix ℂ v w = 1 := by
    rw [adjMatrix_apply]
    rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply] at horth
  have hones (w : Bool) : (ones w : ℂ) = 1 := rfl
  simpa only [h, hones, map_one, mul_one, one_mul, PiLp.zero_apply] using horth

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem compressed_eq_zero : D.nontrivialOperator 2 = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  rw [coe_nontrivialOperator_apply D (by decide) regular]
  exact adjOperator_zero_of_mem_nontrivial x x.property

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem radius_zero : D.nontrivialSpectralRadius 2 = 0 := by
  rw [nontrivialSpectralRadius_eq, compressed_eq_zero, spectrum.spectralRadius_zero, ENNReal.toReal_zero]

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem norm_bound : ‖D.adjOperator‖ ≤ (2 : ℝ) :=
  regular.norm_adjOperator_le

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem preserves_nontrivial (x : D.nontrivialSpace 2) :
    D.adjOperator x ∈ D.nontrivialSpace 2 :=
  adjOperator_mem_nontrivialSpace D (by decide) regular x.property

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem nontrivial_eigenvector (x : EuclideanSpace ℂ Bool)
    (hx : D.adjOperator x = 0) : x ∈ D.nontrivialSpace 2 :=
  mem_nontrivialSpace_of_eigenvector D (by decide) regular (z := 0) (by norm_num) (by simpa using hx)

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem nontrivial_eigenvalue (z : ℂ) (hz : ‖z‖ ≠ 2) (x : EuclideanSpace ℂ Bool)
    (hx : x ≠ 0) (h : D.adjOperator x = z • x) : z = 0 := by
  have hz' := norm_eigenvalue_le_nontrivialSpectralRadius D (by decide) regular
    (by simpa using hz) hx h
  rw [radius_zero] at hz'
  exact norm_le_zero_iff.mp hz'

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem sq_row_sum : ∑ w, (D.adjMatrix ℕ ^ 2) true w = 4 :=
  regular.sum_adjMatrix_pow_row 2 true

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem sq_operator_basis_coord :
    ((D.adjOperator ^ 2) (EuclideanSpace.basisFun Bool ℂ true)) false = 2 := by
  rw [adjOperator_pow_basisFun_apply]
  exact_mod_cast (by decide : (D.adjMatrix ℕ ^ 2) false true = 2)

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem order_bound : ∃ N : ℕ, Fintype.card Bool ≤ N := by
  obtain ⟨N, hN⟩ := exists_card_le_of_isRNormal.{0} (k := 2) (m := 1)
    (by decide) (by decide) 2 (ε := 1) zero_lt_one
  refine ⟨N, hN D connected regular period rnormal ?_⟩
  rw [radius_zero]
  exact sub_nonneg.mpr Real.one_lt_sqrt_two.le

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem no_unbounded_constant_family :
    ¬ ∀ N : ℕ, ∃ _ : Unit, N < Fintype.card Bool := by
  refine no_unbounded_isRNormal_family (k := 2) (m := 1) (by decide) (by decide) 2 (ε := 1)
    zero_lt_one (fun _ : Unit => D) (fun _ => connected) (fun _ => regular) (fun _ => period)
    (fun _ => rnormal) (fun _ => ?_)
  rw [radius_zero]
  exact sub_nonneg.mpr Real.one_lt_sqrt_two.le

private abbrev triangle : Digraph (Fin 3) where
  Adj v w := v ≠ w

private instance : DecidableRel triangle.Adj :=
  fun v w => inferInstanceAs (Decidable (v ≠ w))

set_option maxHeartbeats 100000 in
-- Bound the work of the concrete test.
private theorem triangle_regular : triangle.IsRegularOfDegree 2 :=
  (isRegularOfDegree_iff triangle 2).mpr (by decide)

private abbrev difference : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp _ fun i => if i = 0 then 1 else if i = 1 then -1 else 0

set_option maxHeartbeats 100000 in
-- Bound the coordinate check of the concrete eigenvector.
private theorem triangle_eigenvector : triangle.adjOperator difference = (-1 : ℂ) • difference := by
  apply PiLp.ext
  intro v
  rw [adjOperator_apply, Fin.sum_univ_three]
  have hv : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hv v with rfl | rfl | rfl <;>
    norm_num [triangle, difference, WithLp.ofLp_toLp, PiLp.smul_apply]

set_option maxHeartbeats 100000 in
-- Bound the check of a nonzero nontrivial eigenvalue.
private theorem triangle_radius_ge_one : 1 ≤ triangle.nontrivialSpectralRadius 2 := by
  have hx : difference ≠ 0 := by
    intro h
    have h0 : difference 0 = (0 : EuclideanSpace ℂ (Fin 3)) 0 := congrArg (fun x => x 0) h
    change (1 : ℂ) = 0 at h0
    exact one_ne_zero h0
  have h := norm_eigenvalue_le_nontrivialSpectralRadius triangle (by decide)
    triangle_regular (z := -1) (by norm_num) hx triangle_eigenvector
  simpa only [norm_neg, norm_one] using h

-- The graph with one loop at each vertex makes the adjacency operator the identity.
private def loops (n : ℕ) : Digraph (Fin (n + 1)) where
  Adj v w := v = w

private instance (n : ℕ) : DecidableRel (loops n).Adj :=
  fun v w => inferInstanceAs (Decidable (v = w))

set_option maxHeartbeats 100000 in
-- Bound the entrywise comparison with the identity matrix.
private theorem loops_adjMatrix (n : ℕ) (α : Type*) [Zero α] [One α] :
    (loops n).adjMatrix α = 1 := by
  ext v w
  rw [adjMatrix_apply, Matrix.one_apply]
  rfl

set_option maxHeartbeats 100000 in
-- Bound reduction of the adjacency row and column sums.
private theorem loops_regular (n : ℕ) : (loops n).IsRegularOfDegree 1 := by
  rw [isRegularOfDegree_iff, loops_adjMatrix]
  constructor <;> intro v <;> simp [Matrix.one_apply]

set_option maxHeartbeats 100000 in
-- Bound the verification of the length-one closed walk.
private theorem loops_period (n : ℕ) : (loops n).HasPeriod 1 := by
  refine (hasPeriod_iff (loops n) 1).mpr fun d =>
    ⟨fun hd _ l _ => hd.trans (one_dvd l), fun h => ?_⟩
  exact h 0 1 (by rw [pow_one, adjMatrix_apply]; simp [loops])

set_option maxHeartbeats 100000 in
-- Bound simplification of the matrix-vector product.
private theorem loops_operator_apply (n : ℕ) (x : EuclideanSpace ℂ (Fin (n + 1))) :
    (loops n).adjOperator x = x := by
  change Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) ((loops n).adjMatrix ℂ) x = x
  rw [loops_adjMatrix, map_one]
  rfl

set_option maxHeartbeats 100000 in
-- Bound elaboration of the one-dimensional decomposition.
private theorem loops_rnormal (n : ℕ) : (loops n).IsRNormal 1 := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℂ
  refine (isRNormal_iff (loops n) 1).mpr
    ⟨n + 1, fun i => Submodule.span ℂ {b i}, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (finrank_span_singleton (b.toBasis.ne_zero i)).le
  · rw [← Submodule.span_range_eq_iSup]
    exact b.toBasis.span_eq
  · intro i j hij x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [inner_smul_left, inner_smul_right, b.inner_eq_zero hij, mul_zero]
  · intro i x hx
    rwa [loops_operator_apply]

set_option maxHeartbeats 100000 in
-- Bound the check that the compression vanishes.
private theorem loops_radius_zero (n : ℕ) : (loops n).nontrivialSpectralRadius 1 = 0 := by
  have hzero : (loops n).nontrivialOperator 1 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    rw [coe_nontrivialOperator_apply (loops n) (by decide) (loops_regular n), loops_operator_apply]
    exact inner_self_eq_zero.mp <|
      (mem_nontrivialSpace_iff (loops n) 1 x.1).mp x.2 1 (by norm_num) x.1
        (by simp [loops_operator_apply])
  rw [nontrivialSpectralRadius_eq, hzero, spectrum.spectralRadius_zero, ENNReal.toReal_zero]

set_option maxHeartbeats 100000 in
-- Bound the numerical check of the fixed positive gap.
private theorem loops_gap (n : ℕ) :
    (loops n).nontrivialSpectralRadius 1 ≤ Real.sqrt ((1 : ℕ) : ℝ) - (1 / 2 : ℝ) := by
  rw [loops_radius_zero, Nat.cast_one, Real.sqrt_one]
  norm_num

set_option maxHeartbeats 100000 in
-- The other hypotheses alone admit an unbounded family, so connectivity is essential.
private theorem unbounded_without_connected :
    (∀ n : ℕ, (loops n).IsRegularOfDegree 1) ∧
    (∀ n : ℕ, (loops n).HasPeriod 1) ∧
    (∀ n : ℕ, (loops n).IsRNormal 1) ∧
    (∀ n : ℕ, (loops n).nontrivialSpectralRadius 1 ≤ Real.sqrt ((1 : ℕ) : ℝ) - (1 / 2 : ℝ)) ∧
    (∀ N : ℕ, ∃ n : ℕ, N < Fintype.card (Fin (n + 1))) :=
  ⟨loops_regular, loops_period, loops_rnormal, loops_gap, fun N => ⟨N, by simp⟩⟩

set_option maxHeartbeats 100000 in
-- Bound the application of the order bound at its degree-one boundary.
private theorem order_bound_degree_one : ∃ N : ℕ, Fintype.card (Fin 1) ≤ N := by
  have hconn : (loops 0).toSimpleGraphInclusive.Connected := by
    rw [SimpleGraph.connected_iff]
    exact ⟨fun v w => (Subsingleton.elim (α := Fin 1) v w) ▸ SimpleGraph.Reachable.rfl, ⟨0⟩⟩
  obtain ⟨N, hN⟩ := exists_card_le_of_isRNormal.{0} (k := 1) (m := 1)
    (by decide) (by decide) 1 (ε := 1 / 2) (by norm_num)
  exact ⟨N, hN (loops 0) hconn (loops_regular 0) (loops_period 0) (loops_rnormal 0) (loops_gap 0)⟩

set_option maxHeartbeats 100000 in
-- Bound elaboration of the period-one spectral constraint.
private theorem peripheral_period_one {z : ℂ} (hz : ‖z‖ = 2) (x : EuclideanSpace ℂ Bool)
    (hx : D.adjOperator x = z • x) (hx0 : x ≠ 0) : z = 2 := by
  simpa only [pow_one, Nat.cast_ofNat] using
    pow_eq_of_peripheral_eigenvector D (by decide) regular connected period hz hx hx0

private def nonregular : Digraph Bool where
  Adj v _ := v = true

private instance : DecidableRel nonregular.Adj :=
  fun v _ => inferInstanceAs (Decidable (v = true))

set_option maxHeartbeats 100000 in
-- Bound the calculation of the basis vectors and their images.
private theorem nontrivialSpace_not_invariant_without_regularity :
    ∃ x : EuclideanSpace ℂ Bool,
      x ∈ nonregular.nontrivialSpace 1 ∧ nonregular.adjOperator x ∉ nonregular.nontrivialSpace 1 := by
  let eTrue : EuclideanSpace ℂ Bool := WithLp.toLp _ fun v => if v then 1 else 0
  let eFalse : EuclideanSpace ℂ Bool := WithLp.toLp _ fun v => if v then 0 else 1
  have hTrue : nonregular.adjOperator eTrue = (1 : ℂ) • eTrue := by
    apply PiLp.ext
    intro v
    rw [adjOperator_apply]
    simp_rw [adjMatrix_apply]
    cases v <;> simp [nonregular, eTrue]
  have hFalse : nonregular.adjOperator eFalse = eTrue := by
    apply PiLp.ext
    intro v
    rw [adjOperator_apply]
    simp_rw [adjMatrix_apply]
    cases v <;> simp [nonregular, eTrue, eFalse]
  refine ⟨eFalse, ?_, ?_⟩
  · rw [mem_nontrivialSpace_iff]
    intro z hz y hy
    have hz0 : z ≠ 0 := by
      rintro rfl
      norm_num at hz
    have hy0 : y false = 0 := by
      have h := congrArg (fun u : EuclideanSpace ℂ Bool => u false) hy
      rw [adjOperator_apply] at h
      simp_rw [adjMatrix_apply] at h
      simp [nonregular] at h
      exact h.resolve_left hz0
    simp [PiLp.inner_apply, RCLike.inner_apply, eFalse, hy0]
  · rw [hFalse, mem_nontrivialSpace_iff]
    intro h
    have himpossible := h 1 (by norm_num) eTrue hTrue
    have hnorm : inner ℂ eTrue eTrue = (1 : ℂ) := by
      rw [PiLp.inner_apply]
      simp [eTrue]
    exact one_ne_zero (hnorm.symm.trans himpossible)

end Digraph.AlonBoppanaTests
