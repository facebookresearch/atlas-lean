/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.EquidistantCircularSplitNetworks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-! # Tests for equidistant circular split networks -/

namespace DomainsTest.Biology.Phylogenetics.EquidistantCircularSplitNetworks

open Domains.Biology.Phylogenetics.EquidistantCircularSplitNetworks Finset

/-- The complete circular split system on three leaves consists of the splits recorded by
$\{1\}$, $\{2\}$, $\{3\}$, $\{1, 2\}$ and $\{2, 3\}$. -/
example : completeSplitSystem 3 = {{1}, {2}, {3}, {1, 2}, {2, 3}} := by
  rw [completeSplitSystem_def]
  decide

/-- The complete circular split system on five leaves has fourteen splits, and four leaves form
six leaf pairs $(i, j)$ with $i < j$. -/
example : (completeSplitSystem 5).card = 14 ∧ (leafPairs 4).card = 6 :=
  ⟨(card_completeSplitSystem 5).trans rfl, (card_leafPairs 4).trans rfl⟩

/-- On the complete circular split system on three leaves, weight $1$ on the three single-leaf
splits and weight $0$ on the other two splits form an equidistant weighting. -/
example : IsEquidistant 3 (completeSplitSystem 3) fun A => if A.card = 1 then 1 else 0 := by
  have hK : completeSplitSystem 3 = {{1}, {2}, {3}, {1, 2}, {2, 3}} := by
    rw [completeSplitSystem_def]
    decide
  rw [isEquidistant_iff]
  intro i hi j hj
  obtain ⟨hi1, hi3⟩ := mem_Icc.mp hi
  obtain ⟨hj1, hj3⟩ := mem_Icc.mp hj
  rw [hK]
  interval_cases i <;> interval_cases j <;> simp (config := { decide := true }) [splitDistance_def]

/-- The point whose three leaf distances all equal $2$ lies in the equidistant cone of the
complete circular split system on three leaves. -/
example : (fun _ => (2 : ℝ)) ∈ equidistantCone 3 (completeSplitSystem 3) := by
  rw [← SetLike.mem_coe, equidistantCone_complete_eq (by norm_num)]
  have h : ∀ i j, (i, j) ∈ leafPairs 3 → leafCoord 3 i j (fun _ => (2 : ℝ)) = 2 :=
    fun i j hij => by rw [leafCoord_apply hij]
  intro ℓ hℓ
  rcases mem_facetInequalities.1 hℓ with
    ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨i, j, hi, hij, hj, rfl⟩
  · obtain rfl : i = 2 := by simp only [mem_Icc] at hi; omega
    simp [h 1 3 (mem_leafPairs.2 (by decide)), h 1 2 (mem_leafPairs.2 (by decide))]
  · obtain rfl : i = 2 := by simp only [mem_Icc] at hi; omega
    simp [h 1 3 (mem_leafPairs.2 (by decide)), h 2 3 (mem_leafPairs.2 (by decide))]
  · obtain rfl : i = 2 := by simp only [mem_Icc] at hi; omega
    simp [h 1 3 (mem_leafPairs.2 (by decide)), h 1 2 (mem_leafPairs.2 (by decide)),
      h 2 3 (mem_leafPairs.2 (by decide))]
  · omega

/-- The point with $\delta(1, 2) = 2$ and $\delta(1, 3) = \delta(2, 3) = 1$ is not in the
equidistant cone of the complete circular split system on three leaves. -/
example : ¬ (fun p : leafPairs 3 => if p.1 = (1, 2) then (2 : ℝ) else 1) ∈
    equidistantCone 3 (completeSplitSystem 3) := by
  intro hv
  have := facetInequalities_nonneg subset_rfl hv
    (mem_facetInequalities.2 (Or.inl ⟨2, by simp, rfl⟩) :
      leafCoord 3 1 3 - leafCoord 3 1 2 ∈ facetInequalities 3)
  rw [LinearMap.sub_apply, leafCoord_apply (mem_leafPairs.2 (by decide)),
    leafCoord_apply (mem_leafPairs.2 (by decide))] at this
  norm_num at this

/-- The point $\delta(1, 2) = -1$ is not in the equidistant cone of the complete circular split
system on two leaves. -/
example : ¬ (fun _ => (-1 : ℝ)) ∈ equidistantCone 2 (completeSplitSystem 2) := by
  rw [← SetLike.mem_coe, equidistantCone_two]
  simp [leafCoord_apply (show ((1 : ℕ), (2 : ℕ)) ∈ leafPairs 2 from mem_leafPairs.2 (by decide))]

/-- For every $n$, the equidistant cones of the empty split system and of $KN_n$, the complete
circular split system, are faces of the equidistant cone of $KN_n$. -/
example (n : ℕ) :
    (equidistantCone n ∅).IsFaceOf (equidistantCone n (completeSplitSystem n)) ∧
      (equidistantCone n (completeSplitSystem n)).IsFaceOf
        (equidistantCone n (completeSplitSystem n)) :=
  ⟨equidistantCone_isFaceOf (empty_subset _), equidistantCone_isFaceOf subset_rfl⟩

open WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted in
/-- On the four points $0, 1, 2, 3$, the split metric of the interval $\{1, 2\}$ satisfies the
Kalmanson condition. -/
example : IsKalmanson (splitMetric (Icc (1 : Fin 4) 2)) := by
  refine IsCircularSplitDistance.isKalmanson (isCircularSplitDistance_iff.2
    ⟨fun A => if A = Icc 1 2 then 1 else 0, fun A => by dsimp only; split_ifs <;> norm_num,
      fun A hA => ⟨1, 2, by simpa using hA⟩, fun x y => ?_⟩)
  rw [Fintype.sum_eq_single (Icc 1 2) fun A hA => by simp [hA]]
  simp

/-- For one leaf the inequality description holds as well: the equidistant cone of $KN_1$ is
the set of points meeting every listed inequality, of which there are none. -/
example : (equidistantCone 1 (completeSplitSystem 1) : Set (leafPairs 1 → ℝ)) =
      {v | ∀ ℓ ∈ facetInequalities 1, 0 ≤ ℓ v} ∧ facetInequalities 1 = ∅ :=
  ⟨equidistantCone_complete_eq (by norm_num), facetInequalities_eq_empty_of_le_two (by norm_num)⟩

/-- The complete circular split system on four leaves has four single-leaf splits and five
splits with at least two taxa on each side. -/
example : ((completeSplitSystem 4).filter fun A => A.card = 1).card = 4 ∧
    ((completeSplitSystem 4).filter fun A => 2 ≤ A.card ∧ A.card + 2 ≤ 4 + 1).card = 5 :=
  ⟨(card_filter_completeSplitSystem (by norm_num)).1,
    (card_filter_completeSplitSystem (by norm_num)).2.trans rfl⟩

/-- The $3 \times 3$ identity matrix lies in $CRY_3$, the Chan–Robbins–Yuen polytope for $n = 3$. -/
example : (1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ chanRobbinsYuen 3 :=
  mem_chanRobbinsYuen.2 ⟨(doublyStochastic ℝ (Fin 3)).one_mem,
    fun i j hij => Matrix.one_apply_ne fun h => by
      subst h
      omega⟩

/-- The $3 \times 3$ permutation matrix of $\sigma : 0 \mapsto 1 \mapsto 2 \mapsto 0$, whose row
$i$ has its single $1$ in column $\sigma(i)$, is doubly stochastic but not in $CRY_3$. -/
example : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1).permMatrix ℝ ∈
      doublyStochastic ℝ (Fin 3) ∧
    (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1).permMatrix ℝ ∉ chanRobbinsYuen 3 := by
  refine ⟨permMatrix_mem_doublyStochastic, fun hx => ?_⟩
  obtain ⟨-, h⟩ := mem_chanRobbinsYuen.1 hx
  have := h 2 0 (by decide)
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_def] at this

/-- The permutation matrix of $\sigma : 0 \mapsto 1 \mapsto 2 \mapsto 0$ above has its ones
exactly at $(0, 1)$, $(1, 2)$ and $(2, 0)$, and zeros elsewhere. -/
example : ∀ i j : Fin 3, (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1).permMatrix ℝ i j =
    if (i, j) = (0, 1) ∨ (i, j) = (1, 2) ∨ (i, j) = (2, 0) then 1 else 0 := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.swap_apply_def]

/-- For every $n$, $CRY_n$ is an extreme subset of the set of doubly stochastic real $n \times n$
matrices. -/
example (n : ℕ) :
    IsExtreme ℝ (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ))
      (chanRobbinsYuen n) :=
  ((chanRobbinsYuen_nonempty_and_isExposed n).2).isExtreme

/-- The equidistant cone of the two splits recorded by $\{1\}$ and $\{2, 3\}$ is a face of the
equidistant cone of the complete circular split system on three leaves. -/
example : (equidistantCone 3 {{1}, {2, 3}}).IsFaceOf
    (equidistantCone 3 (completeSplitSystem 3)) := by
  refine equidistantCone_isFaceOf fun A hA => mem_completeSplitSystem.2 ?_
  simp only [mem_insert, mem_singleton] at hA
  rcases hA with rfl | rfl
  · exact ⟨1, 1, le_rfl, le_rfl, by norm_num, by decide, by decide⟩
  · exact ⟨2, 3, by norm_num, by norm_num, le_rfl, by decide, by decide⟩

/-- On three leaves, the point with $\delta(1, 2) = 0$ and $\delta(1, 3) = \delta(2, 3) = 2$ lies in
the equidistant cone of the two splits recorded by $\{1, 2\}$ and $\{3\}$. -/
example : (fun p : leafPairs 3 => if p.1 = (1, 2) then (0 : ℝ) else 2) ∈
    equidistantCone 3 {{1, 2}, {3}} := by
  refine mem_equidistantCone.2 ⟨fun _ => 1, fun _ _ => zero_le_one, ?_, ?_⟩
  · rw [isEquidistant_iff]
    intro i hi j hj
    obtain ⟨hi1, hi3⟩ := mem_Icc.mp hi
    obtain ⟨hj1, hj3⟩ := mem_Icc.mp hj
    interval_cases i <;> interval_cases j <;>
      simp (config := { decide := true }) [splitDistance_def]
  · rintro ⟨⟨i, j⟩, hij⟩
    obtain ⟨hi, hij, hj⟩ := mem_leafPairs.1 hij
    dsimp only at hi hij hj ⊢
    have hi2 : i ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;>
      simp (config := { decide := true }) [splitDistance_def] <;> norm_num

/-- For every $n$, the zero vector lies in $PEDC_n$, the truncated equidistant cone. -/
example (n : ℕ) : (0 : leafPairs n → ℝ) ∈ truncatedEquidistantCone n :=
  mem_truncatedEquidistantCone.2 ⟨zero_mem _, by simp⟩

/-- On three leaves, the coordinate functional at $(2, 1)$, which is not a leaf pair, is zero. -/
example : leafCoord 3 2 1 = 0 :=
  leafCoord_of_notMem fun h => by simp [mem_leafPairs] at h

/-- The zero function on the four points $0, 1, 2, 3$ satisfies the Kalmanson condition. -/
example : IsKalmanson (fun _ _ : Fin 4 => (0 : ℝ)) :=
  isKalmanson_iff.2 fun _ _ _ _ _ _ _ => by simp

/-- For every $k$, the vertex-lattice count of the empty subset of $\mathbb R$ is $0$. -/
example (k : ℕ) : vertexLatticeCount (∅ : Set ℝ) k = 0 := by
  simp [vertexLatticeCount_def]

end DomainsTest.Biology.Phylogenetics.EquidistantCircularSplitNetworks
