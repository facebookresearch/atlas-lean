/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.BarJointRigidity

import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# Tests for global rigidity of bar-joint frameworks

Each definition of `MathlibExt.Geometry.Euclidean.BarJointRigidity` is checked by unfolding it
on concrete frameworks on the line `ℝ` or in `ℝ^d`.

* `IsEquivalentFramework`: the path `0 — 1 — 2` at positions `0, 1, 2` is equivalent to the
  folded positions `0, 1, 0`, but not to `0, 2, 3`.
* `IsGloballyRigid`: the folded realization shows that this path is not globally rigid on the
  line; the triangle at the same positions and a single edge at `0, 1` are globally rigid.
* `IsRigid`: a single edge is rigid; two vertices without an edge at `0, 1` are not; the path
  on `ℕ` at positions `0, 1, 2, …` is rigid.
* `pathPower`: adjacency at distance `2` and `3`, non-adjacency at larger distances and on the
  diagonal.
* `IsGenericConfiguration`: every configuration in `ℝ^0` is generic; a zero coordinate, two
  equal coordinates of two points, or two equal coordinates of one point in `ℝ^2` are not.
* `IsGenericallyGloballyRigid`: the triangle is generically globally `d`-rigid for every `d`,
  while two vertices without an edge are generically globally `0`-rigid but not `1`-rigid.
* `IsEquilibriumStress` and `stressMatrix`: the triangle at `0, 1, 3` with weights `6, -2, 3`
  carries an equilibrium stress, wrong weights or a weight on a non-edge or on the diagonal
  do not, and the stress matrix has the expected entries and annihilates the constant and
  position vectors.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.Euclidean.BarJointRigidity

open MathlibExt.Geometry.Rigidity SimpleGraph

/-- **Beads at `0, 1, 2` on a line.** The positions `0, 1, 2` in `ℝ`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (frameworks). -/
def line012 : Fin 3 → ℝ := ![0, 1, 2]

/-- **The path folded back.** The positions `0, 1, 0` in `ℝ`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (equivalent frameworks). -/
def folded : Fin 3 → ℝ := ![0, 1, 0]

/-- **Folding keeps the path's edge lengths.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (equivalent frameworks). -/
theorem equivalent_folded : IsEquivalentFramework (pathGraph 3) line012 folded := by
  intro i j h
  rw [pathGraph_adj] at h
  fin_cases i <;> fin_cases j <;> simp at h <;>
    norm_num [line012, folded, Real.dist_eq]

/-- **Stretching an edge breaks equivalence.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (equivalent frameworks). -/
theorem not_equivalent_stretched :
    ¬ IsEquivalentFramework (pathGraph 3) line012 ![0, 2, 3] := by
  intro h
  have h01 := h (i := 0) (j := 1) (by simp [pathGraph_adj])
  norm_num [line012, Real.dist_eq] at h01

/-- **A path on the line is not globally rigid.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (global rigidity; cycles and paths on the line). -/
theorem not_isGloballyRigid_path : ¬ IsGloballyRigid (pathGraph 3) line012 := by
  intro h
  have h02 := congruent_iff_dist_eq.mp (h folded equivalent_folded) 0 2
  norm_num [line012, folded, Real.dist_eq] at h02

/-- **The triangle is globally rigid, by unfolding.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (global rigidity). -/
theorem isGloballyRigid_triangle : IsGloballyRigid (⊤ : SimpleGraph (Fin 3)) line012 := by
  intro q hq
  refine congruent_iff_dist_eq.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · exact hq hij

/-- **A single edge is globally rigid, by unfolding.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (global rigidity). -/
theorem isGloballyRigid_edge : IsGloballyRigid (pathGraph 2) ![(0 : ℝ), 1] := by
  intro q hq
  have h01 : dist (q 0) (q 1) = dist ((![(0 : ℝ), 1]) 0) (![(0 : ℝ), 1] 1) :=
    hq (by simp [pathGraph_adj])
  refine congruent_iff_dist_eq.mpr fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simp
  · exact h01
  · have h10 := (dist_comm (q 1) (q 0)).trans h01
    simpa using h10
  · simp

/-- **A single edge is rigid, by unfolding.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (rigid frameworks). -/
theorem isRigid_edge : IsRigid (pathGraph 2) ![(0 : ℝ), 1] := by
  refine ⟨1, one_pos, (Set.finite_singleton
    fun i j ↦ dist ((![(0 : ℝ), 1]) i) (![(0 : ℝ), 1] j)).subset ?_⟩
  rintro _ ⟨q, ⟨-, hq⟩, rfl⟩
  funext i j
  exact congruent_iff_dist_eq.mp (isGloballyRigid_edge q hq) i j

/-- **Two vertices without an edge are not rigid.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (rigid and flexible frameworks). -/
theorem not_isRigid_bot : ¬ IsRigid (⊥ : SimpleGraph (Fin 2)) ![(0 : ℝ), 1] := by
  rintro ⟨ε, hε, hfin⟩
  let g : ℕ → Fin 2 → ℝ := fun k ↦ ![0, 1 + ε / (k + 2)]
  refine Set.infinite_of_injective_forall_mem (f := fun k ↦ fun i j ↦ dist (g k i) (g k j))
    ?_ ?_ hfin
  · intro k l hkl
    have h := congrFun (congrFun hkl 0) 1
    have hk : (0 : ℝ) < k + 2 := by positivity
    have hl : (0 : ℝ) < l + 2 := by positivity
    simp only [g, Real.dist_eq, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub,
      abs_neg] at h
    rw [abs_of_pos (by positivity), abs_of_pos (by positivity)] at h
    have h' : ε / (k + 2) = ε / (l + 2) := by linarith
    field_simp at h'
    exact_mod_cast (by nlinarith : (k : ℝ) = l)
  · intro k
    refine ⟨g k, ⟨fun i ↦ ?_, fun _ _ h ↦ absurd h (by simp)⟩, rfl⟩
    have hk : (0 : ℝ) < k + 2 := by positivity
    fin_cases i
    · simpa [g] using hε
    · simp only [g, Real.dist_eq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
        add_sub_cancel_left]
      rw [abs_of_pos (by positivity), div_lt_iff₀ hk]
      nlinarith

/-- **The path on `ℕ` is rigid on the line.** The framework of `hasse ℕ` at the positions
`0, 1, 2, …` in `ℝ` is rigid.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (rigid frameworks). -/
theorem isRigid_hasse_nat : IsRigid (hasse ℕ) fun n : ℕ ↦ (n : ℝ) := by
  refine ⟨1 / 2, by norm_num, (Set.finite_singleton fun i j : ℕ ↦ dist (i : ℝ) j).subset ?_⟩
  rintro _ ⟨q, ⟨hq, he⟩, rfl⟩
  have key : ∀ n : ℕ, q n = q 0 + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : dist (q n) (q (n + 1)) = dist (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
        he (by simp [hasse_adj])
      have h0 := hq 0
      have h3 := hq (n + 1)
      simp only [Real.dist_eq, Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero] at h1 h0 h3
      rw [show (n : ℝ) - (n + 1) = -1 by ring, abs_neg, abs_one] at h1
      rw [abs_lt] at h0 h3
      obtain ⟨h0a, h0b⟩ := h0
      obtain ⟨h3a, h3b⟩ := h3
      rcases (abs_eq zero_le_one).mp h1 with h | h <;> push_cast <;> linarith
  funext i j
  change dist (q i) (q j) = dist (i : ℝ) j
  rw [key i, key j, Real.dist_eq, Real.dist_eq]
  congr 1
  ring

example : (pathPower 5 2).Adj 1 3 := by decide
example : (pathPower 5 2).Adj 4 2 := by decide
example : ¬ (pathPower 5 2).Adj 0 3 := by decide
example : ¬ (pathPower 5 2).Adj 2 2 := by decide
example : (pathPower 5 3).Adj 0 3 := by decide
example : ¬ (pathPower 5 3).Adj 0 4 := by decide

/-- **Every configuration in `ℝ^0` is generic.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (generic frameworks). -/
theorem isGenericConfiguration_dim_zero (ρ : Fin 3 → EuclideanSpace ℝ (Fin 0)) :
    IsGenericConfiguration ρ :=
  algebraicIndependent_empty_type

/-- **A zero coordinate is not generic.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (generic frameworks). -/
theorem not_isGenericConfiguration_zero :
    ¬ IsGenericConfiguration (fun _ : Fin 1 ↦ (WithLp.toLp 2 ![(0 : ℝ)] :
      EuclideanSpace ℝ (Fin 1))) := by
  intro h
  have h0 := h.eq_zero_of_aeval_eq_zero (MvPolynomial.X (0, 0)) (by simp)
  exact MvPolynomial.X_ne_zero _ h0

/-- **Two equal coordinates are not generic**, whatever their common value `c`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (generic frameworks). -/
theorem not_isGenericConfiguration_repeated (c : ℝ) :
    ¬ IsGenericConfiguration (fun _ : Fin 2 ↦ (WithLp.toLp 2 ![c] :
      EuclideanSpace ℝ (Fin 1))) := by
  intro h
  have h0 := h.eq_zero_of_aeval_eq_zero (MvPolynomial.X (0, 0) - MvPolynomial.X (1, 0))
    (by simp)
  rw [sub_eq_zero] at h0
  have := MvPolynomial.X_injective h0
  simp at this

/-- **Equal coordinates of one point are not generic**, whatever their common value `c`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (generic frameworks). -/
theorem not_isGenericConfiguration_equal_coordinates (c : ℝ) :
    ¬ IsGenericConfiguration (fun _ : Fin 1 ↦ (WithLp.toLp 2 ![c, c] :
      EuclideanSpace ℝ (Fin 2))) := by
  intro h
  have h0 := h.eq_zero_of_aeval_eq_zero (MvPolynomial.X (0, 0) - MvPolynomial.X (0, 1))
    (by simp)
  rw [sub_eq_zero] at h0
  have := MvPolynomial.X_injective h0
  simp at this

/-- **The triangle is generically globally rigid in every dimension, by unfolding.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (global `d`-rigidity of graphs). -/
theorem isGenericallyGloballyRigid_triangle (d : ℕ) :
    IsGenericallyGloballyRigid d (⊤ : SimpleGraph (Fin 3)) := by
  intro ρ _ q hq
  refine congruent_iff_dist_eq.mpr fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp
  · exact hq hij

/-- **Two vertices without an edge are not generically globally rigid on the line.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (global `d`-rigidity of graphs). -/
theorem not_isGenericallyGloballyRigid_bot :
    ¬ IsGenericallyGloballyRigid 1 (⊥ : SimpleGraph (Fin 2)) := by
  intro h
  obtain ⟨ρ, hρ⟩ := exists_isGenericConfiguration (V := Fin 2) 1
  have hne : ρ 0 ≠ ρ 1 := by
    intro e
    have h0 := hρ.eq_zero_of_aeval_eq_zero (MvPolynomial.X (0, 0) - MvPolynomial.X (1, 0))
      (by simp [e])
    rw [sub_eq_zero] at h0
    have := MvPolynomial.X_injective h0
    simp at this
  let q : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![ρ 0, ρ 0 + (2 : ℝ) • (ρ 1 - ρ 0)]
  have hq := congruent_iff_dist_eq.mp (h ρ hρ q fun _ _ hij ↦ absurd hij (by simp)) 0 1
  have hpos : 0 < dist (ρ 0) (ρ 1) := dist_pos.mpr hne
  have h2 : dist (q 0) (q 1) = 2 * dist (ρ 0) (ρ 1) := by
    simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, dist_eq_norm, sub_add_cancel_left,
      norm_neg, norm_smul, Real.norm_two]
    rw [norm_sub_rev]
  linarith

/-- **Two vertices without an edge are generically globally rigid in `ℝ^0`.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 2.1 (global `d`-rigidity of graphs). -/
theorem isGenericallyGloballyRigid_bot_dim_zero :
    IsGenericallyGloballyRigid 0 (⊥ : SimpleGraph (Fin 2)) := by
  intro ρ _ q _
  refine congruent_iff_dist_eq.mpr fun i j ↦ ?_
  simp [EuclideanSpace.dist_eq]

/-- **Points `0, 1, 3` for a stressed triangle.** The positions `0, 1, 3` in `ℝ`.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.3 (equilibrium stresses). -/
def line013 : Fin 3 → ℝ := ![0, 1, 3]

/-- **Stress weights on the triangle.** The weights `6` on `01`, `-2` on `02` and `3`
on `12`, symmetric with zero diagonal.

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.3 (equilibrium stresses). -/
def triangleStress : Fin 3 → Fin 3 → ℝ := ![![0, 6, -2], ![6, 0, 3], ![-2, 3, 0]]

/-- **An equilibrium stress of the triangle, by unfolding.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.3 (equilibrium stresses). -/
theorem isEquilibriumStress_triangle :
    IsEquilibriumStress (⊤ : SimpleGraph (Fin 3)) line013 triangleStress := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro i j h
    have hij : i = j := by simpa using h
    subst hij
    fin_cases i <;> rfl
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_three, line013, triangleStress] <;> norm_num

/-- **Wrong weights are not in equilibrium.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.3 (equilibrium stresses). -/
theorem not_isEquilibriumStress_unbalanced :
    ¬ IsEquilibriumStress (⊤ : SimpleGraph (Fin 3)) line013
      ![![0, 1, 0], ![1, 0, 0], ![0, 0, 0]] := by
  rintro ⟨-, -, h⟩
  have h0 := h 0
  simp [Fin.sum_univ_three, line013] at h0

/-- **A weight on a non-edge is not allowed.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.3 (equilibrium stresses). -/
theorem not_isEquilibriumStress_nonEdge :
    ¬ IsEquilibriumStress (pathGraph 3) line013 triangleStress := by
  rintro ⟨-, h, -⟩
  have h02 := h 0 2 (by simp [pathGraph_adj])
  norm_num [triangleStress] at h02

/-- **Asymmetric weights are not a stress.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.3 (equilibrium stresses). -/
theorem not_isEquilibriumStress_asymmetric :
    ¬ IsEquilibriumStress (⊤ : SimpleGraph (Fin 3)) line013
      ![![0, 6, -2], ![5, 0, 3], ![-2, 3, 0]] := by
  rintro ⟨h, -, -⟩
  have h01 := h 0 1
  norm_num at h01

/-- **A weight on the diagonal is not allowed.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.3 (equilibrium stresses). -/
theorem not_isEquilibriumStress_diagonal :
    ¬ IsEquilibriumStress (⊤ : SimpleGraph (Fin 3)) line013
      ![![1, 0, 0], ![0, 0, 0], ![0, 0, 0]] := by
  rintro ⟨-, h, -⟩
  have h00 := h 0 0 (by simp)
  norm_num at h00

example : stressMatrix triangleStress 0 0 = 4 := by
  simp [stressMatrix, triangleStress, Fin.sum_univ_three]; norm_num
example : stressMatrix triangleStress 1 1 = 9 := by
  simp [stressMatrix, triangleStress, Fin.sum_univ_three]; norm_num
example : stressMatrix triangleStress 0 1 = -6 := by
  simp [stressMatrix, triangleStress]
example : stressMatrix triangleStress 2 0 = 2 := by
  simp [stressMatrix, triangleStress]

/-- **The stress matrix annihilates the constant vector and the positions.**

Source: S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D
genome reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700
(2024), Section 4.3 (stress matrices as weighted Laplacians). -/
theorem stressMatrix_mulVec_triangle :
    (stressMatrix triangleStress).mulVec (fun _ ↦ 1) = 0 ∧
      (stressMatrix triangleStress).mulVec line013 = 0 := by
  constructor <;> funext i <;> fin_cases i <;>
    simp [stressMatrix, triangleStress, line013, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> norm_num

end MathlibExtTest.Geometry.Euclidean.BarJointRigidity
