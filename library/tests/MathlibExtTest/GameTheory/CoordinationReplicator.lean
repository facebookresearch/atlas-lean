/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CoordinationReplicator

/-! # Tests for discrete replicator dynamics in coordination games

The example game is the weak-selection coordination game `B = [[11/10, 9/10], [9/10, 13/10]]`, the
image of `[[1, 0], [0, 2]]` under `b ↦ 9/10 + b / 5`. The tests check that the four pure profiles
and the mixed profile `((2/3, 1/3), (2/3, 1/3))` are fixed points, that `(e₀, e₀)` is a weakly
stable Nash equilibrium at which the tangent Jacobian and the chart Jacobian are `9/11` times the
identity, and that `(e₀, e₁)` is not a Nash equilibrium. -/

namespace MathlibExtTest.GameTheory.CoordinationReplicator

open Convexity MathlibExt.GameTheory.CoordinationReplicator MathlibExt.GameTheory.LemkeHowsonWanted
open scoped Matrix

private noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ := !![11 / 10, 9 / 10; 9 / 10, 13 / 10]

private lemma B_pos : ∀ i j, 0 < B i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [B]

-- The entries of each row and of each column of `B` are distinct (Lemma 6 applies).
private lemma B_row : ∀ i j j', j ≠ j' → B i j ≠ B i j' := by
  intro i j j'
  fin_cases i <;> fin_cases j <;> fin_cases j' <;> norm_num [B]

private lemma B_col : ∀ j i i', i ≠ i' → B i j ≠ B i' j := by
  intro j i i'
  fin_cases j <;> fin_cases i <;> fin_cases i' <;> norm_num [B]

private noncomputable def e (i : Fin 2) : StdSimplex ℝ (Fin 2) := StdSimplex.single i

private noncomputable def mixed : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![2 / 3, 1 / 3] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])

private noncomputable def uniform : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![1 / 2, 1 / 2] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])

private lemma payoff_e (i j : Fin 2) : payoff B (profileVec (e i, e j)) = B i j := by
  fin_cases i <;> fin_cases j <;>
    simp [payoff, e, profileVec, Matrix.mulVec, dotProduct, B,
      Finsupp.single_apply]

-- One step from the uniform profile, computed by hand: `(B y) = (1, 11/10)`, `xᵀ B y = 21/20`.
example : replicatorMap B (profileVec (uniform, uniform)) =
    (![10 / 21, 11 / 21], ![10 / 21, 11 / 21]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;>
      norm_num [replicatorMap, payoff, uniform, profileVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, B]
  · fin_cases j <;>
      norm_num [replicatorMap, payoff, uniform, profileVec, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, B]

-- The step stays in the product of simplices.
example : replicatorMap B (profileVec (uniform, mixed)) ∈ Set.range profileVec :=
  replicatorMap_mem_range B_pos _

-- The mixed profile `((2/3, 1/3), (2/3, 1/3))` is a fixed point.
example : Function.IsFixedPt (replicatorMap B) (profileVec (mixed, mixed)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;>
      norm_num [replicatorMap, payoff, mixed, profileVec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, B]
  · fin_cases j <;>
      norm_num [replicatorMap, payoff, mixed, profileVec, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, B]

-- Every pure profile is a fixed point, by the equalizer characterization.
example (i j : Fin 2) : Function.IsFixedPt (replicatorMap B) (profileVec (e i, e j)) := by
  have hP : payoff B (profileVec (e i, e j)) ≠ 0 := (payoff_profileVec_pos B_pos _).ne'
  rw [isFixedPt_replicatorMap_iff hP, payoff_e]
  constructor
  · intro k hk
    have : k = i := by
      by_contra h
      simp [e, profileVec, Finsupp.single_apply, Ne.symm h] at hk
    subst this
    simp [e, profileVec, Matrix.mulVec, dotProduct, Finsupp.single_apply]
  · intro l hl
    have : l = j := by
      by_contra h
      simp [e, profileVec, Finsupp.single_apply, Ne.symm h] at hl
    subst this
    simp [e, profileVec, Matrix.vecMul, dotProduct, Finsupp.single_apply]

-- The diagonal pure profile `(e₀, e₀)` is a weakly stable Nash equilibrium.
example : IsWeaklyStable B (e 0) (e 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isBimatrixNash_iff_le]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · fin_cases i <;>
        norm_num [payoff, e, profileVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B,
          Finsupp.single_apply]
    · fin_cases j <;>
        norm_num [payoff, e, profileVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, B, Finsupp.single_apply]
  · intro i hi j j' hj hj'
    have hj0 : j = 0 := by
      by_contra h; simp [e, Ne.symm h] at hj
    have hj'0 : j' = 0 := by
      by_contra h; simp [e, Ne.symm h] at hj'
    rw [hj0, hj'0]
  · intro j hj i i' hi hi'
    have hi0 : i = 0 := by
      by_contra h; simp [e, Ne.symm h] at hi
    have hi'0 : i' = 0 := by
      by_contra h; simp [e, Ne.symm h] at hi'
    rw [hi0, hi'0]

-- The off-diagonal pure profile `(e₀, e₁)` is a fixed point but not a Nash equilibrium.
example : ¬ IsBimatrixNash B B (e 0) (e 1) := by
  rw [isBimatrixNash_iff_le]
  rintro ⟨h, -⟩
  have := h 1
  norm_num [payoff, e, profileVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B,
    Finsupp.single_apply] at this

-- The mixed fixed point is a Nash equilibrium that is not weakly stable.
example : IsBimatrixNash B B mixed mixed ∧ ¬ IsWeaklyStable B mixed mixed := by
  constructor
  · rw [isBimatrixNash_iff_le]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · fin_cases i <;>
        norm_num [payoff, mixed, profileVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B]
    · fin_cases j <;>
        norm_num [payoff, mixed, profileVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, B]
  · rintro ⟨-, h, -⟩
    have := h 0 (by norm_num [mixed]) 0 1 (by norm_num [mixed]) (by norm_num [mixed])
    norm_num [B] at this

-- Lemma 6 needs distinct entries: with the repeated row entry of `[[1, 1], [9/10, 6/5]]`,
-- `(e₀, (4/5, 1/5))` is a weakly stable Nash equilibrium that is not pure.
private noncomputable def B' : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 9 / 10, 6 / 5]

private noncomputable def fourFifths : StdSimplex ℝ (Fin 2) :=
  StdSimplex.ofWeights ![4 / 5, 1 / 5] (fun i => by fin_cases i <;> norm_num)
    (by norm_num [Fin.sum_univ_two])

example : IsWeaklyStable B' (e 0) fourFifths ∧ ¬ IsPure (e 0) fourFifths := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [isBimatrixNash_iff_le]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · fin_cases i <;>
        norm_num [payoff, e, fourFifths, profileVec, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two, B', Finsupp.single_apply]
    · fin_cases j <;>
        norm_num [payoff, e, fourFifths, profileVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
          Fin.sum_univ_two, B', Finsupp.single_apply]
  · intro i hi j j' _ _
    have hi0 : i = 0 := by
      by_contra h; simp [e, Ne.symm h] at hi
    subst hi0
    fin_cases j <;> fin_cases j' <;> norm_num [B']
  · intro j _ i i' hi hi'
    have hi0 : i = 0 := by
      by_contra h; simp [e, Ne.symm h] at hi
    have hi'0 : i' = 0 := by
      by_contra h; simp [e, Ne.symm h] at hi'
    rw [hi0, hi'0]
  · rintro ⟨i, j, -, hj⟩
    have h0 := congrArg (fun w : StdSimplex ℝ (Fin 2) => w.weights 0) hj
    fin_cases j <;> norm_num [fourFifths, Finsupp.single_apply] at h0

-- Lemma 6 applied to the example game.
example {x y : StdSimplex ℝ (Fin 2)} (h : IsWeaklyStable B x y) : IsPure x y :=
  h.isPure B_row B_col

/-! ### Linear stability -/

/-- Every complex root of the characteristic polynomial of `c • 1` is `c`. -/
private lemma eq_of_isRoot_charpoly_smul_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Module.Free ℝ V] [Module.Finite ℝ V] (c : ℝ) {μ : ℂ}
    (h : (((c • 1 : Module.End ℝ V)).charpoly.map (algebraMap ℝ ℂ)).IsRoot μ) : μ = c := by
  rw [LinearMap.charpoly, map_smul, LinearMap.toMatrix_one, Matrix.smul_one_eq_diagonal,
    Matrix.charpoly_diagonal, Polynomial.map_prod] at h
  simp only [Polynomial.IsRoot, Polynomial.eval_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Finset.prod_eq_zero_iff] at h
  obtain ⟨_, _, h⟩ := h
  simpa [sub_eq_zero] using h

-- At the strict equilibrium `(e₀, e₀)` the tangent Jacobian is `9/11` times the identity: its
-- eigenvalues are `B 1 0 / B 0 0` and `B 0 1 / B 0 0`.
private lemma tangentJacobian_e0 :
    tangentJacobian B (profileVec (e 0, e 0)) = (9 / 11 : ℝ) • 1 := by
  have hP : payoff B (profileVec (e 0, e 0)) ≠ 0 := (payoff_profileVec_pos B_pos _).ne'
  ext1 t
  apply Subtype.ext
  rw [tangentJacobian_apply hP, fderiv_replicatorMap_apply hP]
  obtain ⟨h1, h2⟩ := mem_tangentSpace.1 t.2
  rw [Fin.sum_univ_two] at h1 h2
  have e1 : (t : (Fin 2 → ℝ) × (Fin 2 → ℝ)).1 1 = -(t : (Fin 2 → ℝ) × (Fin 2 → ℝ)).1 0 := by
    linarith
  have e2 : (t : (Fin 2 → ℝ) × (Fin 2 → ℝ)).2 1 = -(t : (Fin 2 → ℝ) × (Fin 2 → ℝ)).2 0 := by
    linarith
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;>
      simp [payoff, e, profileVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B,
        Finsupp.single_apply] <;>
      simp only [e1, e2] <;>
      ring
  · fin_cases j <;>
      simp [payoff, e, profileVec, Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        B, Finsupp.single_apply] <;>
      simp only [e1, e2] <;>
      ring

-- The strict equilibrium `(e₀, e₀)` is linearly stable: the hypotheses of Lemmas 9 and 10 are
-- satisfiable in a game with two strategies per player.
example : IsLinearlyStable B (profileVec (e 0, e 0)) := by
  intro μ hμ
  rw [tangentJacobian_e0] at hμ
  rw [eq_of_isRoot_charpoly_smul_one _ hμ, Complex.norm_real, Real.norm_eq_abs]
  norm_num [abs_of_pos]

-- The off-diagonal fixed point `(e₀, e₁)` is not linearly stable, by Lemma 9.
example : ¬ IsLinearlyStable B (profileVec (e 0, e 1)) := by
  intro hstab
  have hfix : Function.IsFixedPt (replicatorMap B) (profileVec (e 0, e 1)) := by
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · fin_cases i <;>
        simp [replicatorMap, payoff, e, profileVec, Matrix.mulVec, dotProduct,
          B, Finsupp.single_apply]
    · fin_cases j <;>
        simp [replicatorMap, payoff, e, profileVec, Matrix.mulVec, Matrix.vecMul, dotProduct,
          B, Finsupp.single_apply]
  have hN := isBimatrixNash_of_isLinearlyStable (r := (e 0, e 1)) hfix
    (payoff_profileVec_pos B_pos _) hstab
  rw [isBimatrixNash_iff_le] at hN
  have := hN.1 1
  norm_num [payoff, e, profileVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, B,
    Finsupp.single_apply] at this

-- Lemma 10 on the example game.
example (r : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2))
    (hfix : Function.IsFixedPt (replicatorMap B) (profileVec r))
    (hstab : IsLinearlyStable B (profileVec r)) : IsWeaklyStable B r.1 r.2 :=
  isWeaklyStable_of_isLinearlyStable hfix (payoff_profileVec_pos B_pos r) hstab

/-! ### Charts and profiles -/

-- `chartLin` drops the coordinate `0` of each player.
example : chartLin (0 : Fin 2) (0 : Fin 2) ((![1, 2], ![3, 4]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) =
    (fun _ => 2, fun _ => 4) := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · obtain ⟨i, hi⟩ := i
    fin_cases i
    · exact absurd rfl hi
    · rfl
  · obtain ⟨j, hj⟩ := j
    fin_cases j
    · exact absurd rfl hj
    · rfl

-- `extendSumZero` restores the dropped coordinate as minus the sum of the others.
example : extendSumZero (0 : Fin 3) (fun i => ((i.1 : ℕ) : ℝ)) = ![-3, 1, 2] := by
  have h := Fintype.sum_eq_add_sum_subtype_ne (fun k : Fin 3 => ((k : ℕ) : ℝ)) 0
  simp only [Fin.sum_univ_three] at h
  funext k
  fin_cases k
  · simp [extendSumZero]
    norm_num at h
    linarith
  · simp [extendSumZero]
  · simp [extendSumZero]

-- `chartInvLin` restores both dropped coordinates.
example : chartInvLin (0 : Fin 2) (0 : Fin 2) (fun _ => 3, fun _ => -1) =
    ((![-3, 3], ![1, -1]) : (Fin 2 → ℝ) × (Fin 2 → ℝ)) := by
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · fin_cases i <;> simp [chartInvLin, extendSumZero]
  · fin_cases j <;> simp [chartInvLin, extendSumZero]

-- On the tangent space, the inverse chart undoes the chart.
example : chartInvLin (0 : Fin 2) (0 : Fin 2)
    (chartLin 0 0 ((![1, -1], ![2, -2]) : (Fin 2 → ℝ) × (Fin 2 → ℝ))) = (![1, -1], ![2, -2]) := by
  have huniv : (Finset.univ : Finset {i : Fin 2 // i ≠ 0}) = {⟨1, by decide⟩} := by decide
  ext i <;> fin_cases i <;> simp [chartInvLin, chartLin, extendSumZero, huniv]

-- The chart Jacobian at `(e₀, e₀)`, in the chart that drops the coordinate `0` of each player,
-- is `9/11` times the identity, as the tangent Jacobian is.
example : chartJacobian B (profileVec (e 0, e 0)) 0 0 = (9 / 11 : ℝ) • 1 := by
  have hP : payoff B (profileVec (e 0, e 0)) ≠ 0 := (payoff_profileVec_pos B_pos _).ne'
  refine LinearMap.ext fun a => ?_
  have h := congrArg (fun f : Module.End ℝ (tangentSpace (Fin 2) (Fin 2)) =>
    ((f ⟨chartInvLin 0 0 a, chartInvLin_mem 0 0 a⟩ : tangentSpace (Fin 2) (Fin 2)) :
      (Fin 2 → ℝ) × (Fin 2 → ℝ))) tangentJacobian_e0
  simp only [tangentJacobian_apply hP] at h
  simp only [chartJacobian, LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    h]
  simp [chartLin_chartInvLin]

-- In the chart that drops the coordinate `1` of each player, the chart Jacobian at `(e₀, e₀)` has
-- the characteristic polynomial of the tangent Jacobian.
example : (chartJacobian B (profileVec (e 0, e 0)) 1 1).charpoly =
    (tangentJacobian B (profileVec (e 0, e 0))).charpoly :=
  charpoly_chartJacobian (payoff_profileVec_pos B_pos _).ne' 1 1


-- The chart that drops the first coordinate of each player separates profiles.
example (w w' : StdSimplex ℝ (Fin 2) × StdSimplex ℝ (Fin 2))
    (h : profileChart 0 0 w = profileChart 0 0 w') : w = w' :=
  profileChart_injective 0 0 h

example : ((![1 / 4, 3 / 4] : Fin 2 → ℝ), (![1, 0] : Fin 2 → ℝ)) ∈ Set.range profileVec := by
  rw [mem_range_profileVec_iff]
  refine ⟨fun i => ?_, ?_, fun j => ?_, ?_⟩ <;>
    first
    | fin_cases i <;> norm_num
    | fin_cases j <;> norm_num
    | norm_num [Fin.sum_univ_two]

end MathlibExtTest.GameTheory.CoordinationReplicator
