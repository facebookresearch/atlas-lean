/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.DegreePlusOneListColoring

/-!
# Tests for degree-plus-one list coloring

The complete graph on three vertices with palettes `{0, 1, 2}` exercises every part of
`degreePlusOneListColoring_specification`: the greedy coloring uses all three colors with
`χ 0 = 0` at the first vertex, the truncated palettes use at most nine colors, the uniform
palettes form an instance, and deleting one vertex leaves exact-size residual palettes.
The edgeless graph on three vertices with surplus palettes `{0, 1, 2, 5}` checks that
truncation discards colors and that greedy minimality holds under a swapped vertex order.
-/

namespace MathlibExtTest.ComputerScience.DegreePlusOneListColoring

open MetaMathlibExt.ComputerScience.DegreePlusOneListColoringWanted

/-- Every vertex of `K₃` has degree two. -/
private theorem k3_deg : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v = 2 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : ∀ w : Fin 3, ((⊤ : SimpleGraph (Fin 3)).neighborFinset w).card = 2 := by
    decide
  exact h v

/-- `K₃` with palettes `{0, 1, 2}` satisfies the D1LC size condition. -/
private theorem k3_hS (v : Fin 3) :
    (⊤ : SimpleGraph (Fin 3)).degree v + 1 ≤ ({0, 1, 2} : Finset ℕ).card := by
  rw [k3_deg v]
  decide

/-- The greedy part of the specification on `K₃`. -/
private theorem k3_greedy : ∀ order : Equiv.Perm (Fin 3),
    ∃ χ : (⊤ : SimpleGraph (Fin 3)).Coloring ℕ,
      (∀ v, χ v ∈ ({0, 1, 2} : Finset ℕ)) ∧
      (∀ v, ((((⊤ : SimpleGraph (Fin 3)).neighborFinset v).filter
        (fun u => order.symm u < order.symm v)).image χ).card ≤
        (⊤ : SimpleGraph (Fin 3)).degree v) ∧
      ∀ v d, d ∈ ({0, 1, 2} : Finset ℕ) →
        (∀ u, (⊤ : SimpleGraph (Fin 3)).Adj u v → order.symm u < order.symm v →
          χ u ≠ d) → χ v ≤ d :=
  (degreePlusOneListColoring_specification 3 (⊤ : SimpleGraph (Fin 3))
    (fun _ => ({0, 1, 2} : Finset ℕ)) k3_hS).1

open scoped BigOperators in
/-- The truncation part of the specification on `K₃`. -/
private theorem k3_trunc : ∃ T : Fin 3 → Finset ℕ,
    (∀ v, T v ⊆ ({0, 1, 2} : Finset ℕ) ∧
      (T v).card = (⊤ : SimpleGraph (Fin 3)).degree v + 1) ∧
    (∀ χ : (⊤ : SimpleGraph (Fin 3)).Coloring ℕ, (∀ v, χ v ∈ T v) →
      ∀ v, χ v ∈ ({0, 1, 2} : Finset ℕ)) ∧
    (Finset.univ.biUnion T).card ≤
      ∑ v, ((⊤ : SimpleGraph (Fin 3)).degree v + 1) ∧
    (∑ v, ((⊤ : SimpleGraph (Fin 3)).degree v + 1)) ≤ 3 ^ 2 ∧
    Nonempty ({c : ℕ // c ∈ Finset.univ.biUnion T} ↪ Fin (3 ^ 2)) :=
  (degreePlusOneListColoring_specification 3 (⊤ : SimpleGraph (Fin 3))
    (fun _ => ({0, 1, 2} : Finset ℕ)) k3_hS).2.1

/-- The uniform-palettes part of the specification on `K₃`. -/
private theorem k3_unif : ∀ Δ : ℕ,
    (∀ v, (⊤ : SimpleGraph (Fin 3)).degree v ≤ Δ) →
    ∀ v, (⊤ : SimpleGraph (Fin 3)).degree v + 1 ≤
      (Finset.Icc 1 (Δ + 1)).card :=
  (degreePlusOneListColoring_specification 3 (⊤ : SimpleGraph (Fin 3))
    (fun _ => ({0, 1, 2} : Finset ℕ)) k3_hS).2.2.1

/-- The residual-palettes part of the specification on `K₃`. -/
private theorem k3_res : ∀ (colored : Finset (Fin 3)) (χ : Fin 3 → ℕ),
    ∀ v : {v : Fin 3 // v ∉ colored},
      (((⊤ : SimpleGraph (Fin 3)).induce {v : Fin 3 | v ∉ colored}).degree v + 1 ≤
        (residualPalette (⊤ : SimpleGraph (Fin 3))
          (fun _ => ({0, 1, 2} : Finset ℕ)) colored χ v.val).card ∧
      ∃ T : Finset ℕ, T ⊆ residualPalette (⊤ : SimpleGraph (Fin 3))
        (fun _ => ({0, 1, 2} : Finset ℕ)) colored χ v.val ∧
        T.card = (((⊤ : SimpleGraph (Fin 3)).induce
          {v : Fin 3 | v ∉ colored}).degree v + 1)) :=
  (degreePlusOneListColoring_specification 3 (⊤ : SimpleGraph (Fin 3))
    (fun _ => ({0, 1, 2} : Finset ℕ)) k3_hS).2.2.2

/-- Every vertex of the edgeless graph on three vertices has degree zero. -/
private theorem bot_deg : ∀ v : Fin 3, (⊥ : SimpleGraph (Fin 3)).degree v = 0 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h : ∀ w : Fin 3, ((⊥ : SimpleGraph (Fin 3)).neighborFinset w).card = 0 := by
    decide
  exact h v

/-- The edgeless graph with surplus palettes `{0, 1, 2, 5}` satisfies the D1LC size
condition. -/
private theorem bot_hS (v : Fin 3) :
    (⊥ : SimpleGraph (Fin 3)).degree v + 1 ≤ ({0, 1, 2, 5} : Finset ℕ).card := by
  rw [bot_deg v]
  decide

/-- The greedy part of the specification on the edgeless graph. -/
private theorem bot_greedy : ∀ order : Equiv.Perm (Fin 3),
    ∃ χ : (⊥ : SimpleGraph (Fin 3)).Coloring ℕ,
      (∀ v, χ v ∈ ({0, 1, 2, 5} : Finset ℕ)) ∧
      (∀ v, ((((⊥ : SimpleGraph (Fin 3)).neighborFinset v).filter
        (fun u => order.symm u < order.symm v)).image χ).card ≤
        (⊥ : SimpleGraph (Fin 3)).degree v) ∧
      ∀ v d, d ∈ ({0, 1, 2, 5} : Finset ℕ) →
        (∀ u, (⊥ : SimpleGraph (Fin 3)).Adj u v → order.symm u < order.symm v →
          χ u ≠ d) → χ v ≤ d :=
  (degreePlusOneListColoring_specification 3 (⊥ : SimpleGraph (Fin 3))
    (fun _ => ({0, 1, 2, 5} : Finset ℕ)) bot_hS).1

open scoped BigOperators in
/-- The truncation part of the specification on the edgeless graph. -/
private theorem bot_trunc : ∃ T : Fin 3 → Finset ℕ,
    (∀ v, T v ⊆ ({0, 1, 2, 5} : Finset ℕ) ∧
      (T v).card = (⊥ : SimpleGraph (Fin 3)).degree v + 1) ∧
    (∀ χ : (⊥ : SimpleGraph (Fin 3)).Coloring ℕ, (∀ v, χ v ∈ T v) →
      ∀ v, χ v ∈ ({0, 1, 2, 5} : Finset ℕ)) ∧
    (Finset.univ.biUnion T).card ≤
      ∑ v, ((⊥ : SimpleGraph (Fin 3)).degree v + 1) ∧
    (∑ v, ((⊥ : SimpleGraph (Fin 3)).degree v + 1)) ≤ 3 ^ 2 ∧
    Nonempty ({c : ℕ // c ∈ Finset.univ.biUnion T} ↪ Fin (3 ^ 2)) :=
  (degreePlusOneListColoring_specification 3 (⊥ : SimpleGraph (Fin 3))
    (fun _ => ({0, 1, 2, 5} : Finset ℕ)) bot_hS).2.1

-- A greedy coloring of `K₃` from `{0, 1, 2}` uses all three colors.
example : ∃ χ : (⊤ : SimpleGraph (Fin 3)).Coloring ℕ,
    (∀ v, χ v ∈ ({0, 1, 2} : Finset ℕ)) ∧
      (({χ 0, χ 1, χ 2} : Finset ℕ) = {0, 1, 2}) := by
  obtain ⟨χ, hmem, -, -⟩ := k3_greedy (Equiv.refl (Fin 3))
  refine ⟨χ, hmem, ?_⟩
  have h01 : χ 0 ≠ χ 1 := χ.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
  have h02 : χ 0 ≠ χ 2 := χ.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  have h12 : χ 1 ≠ χ 2 := χ.valid (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  apply Finset.eq_of_subset_of_card_le
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact hmem 0
    · exact hmem 1
    · exact hmem 2
  · have e1 : ({χ 0, χ 1, χ 2} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem
        (by simp [Finset.mem_insert, Finset.mem_singleton, h01, h02]),
        Finset.card_insert_of_notMem (by simp [Finset.mem_singleton, h12]),
        Finset.card_singleton]
    have e2 : ({0, 1, 2} : Finset ℕ).card = 3 := rfl
    omega

-- The greedy color at the first vertex is the least color of its palette.
example : ∃ χ : (⊤ : SimpleGraph (Fin 3)).Coloring ℕ,
    (∀ v, χ v ∈ ({0, 1, 2} : Finset ℕ)) ∧ χ 0 = 0 := by
  obtain ⟨χ, hmem, -, hmin⟩ := k3_greedy (Equiv.refl (Fin 3))
  refine ⟨χ, hmem, ?_⟩
  have hle := hmin 0 0 (by decide : 0 ∈ ({0, 1, 2} : Finset ℕ)) (by
    intro u _ hlt
    have h2 : u.val < (0 : Fin 3).val := Fin.lt_def.mp hlt
    have h3 : u.val < 0 := h2
    exact absurd h3 (Nat.not_lt_zero _))
  omega

-- The earlier-neighbor colors at any vertex are at most its degree.
example (v : Fin 3) : ∃ χ : (⊤ : SimpleGraph (Fin 3)).Coloring ℕ,
    ((((⊤ : SimpleGraph (Fin 3)).neighborFinset v).filter
      (fun u => (Equiv.refl (Fin 3)).symm u < (Equiv.refl (Fin 3)).symm v)).image
      χ).card ≤ 2 := by
  obtain ⟨χ, -, hcard, -⟩ := k3_greedy (Equiv.refl (Fin 3))
  refine ⟨χ, ?_⟩
  simpa [k3_deg v] using hcard v

-- Truncated palettes sit inside `{0, 1, 2}`, have three colors and use nine at most.
example : ∃ T : Fin 3 → Finset ℕ, (∀ v, T v ⊆ ({0, 1, 2} : Finset ℕ)) ∧
    (∀ v, (T v).card = 3) ∧ (Finset.univ.biUnion T).card ≤ 9 := by
  obtain ⟨T, hT, -, hcard, hsum, -⟩ := k3_trunc
  refine ⟨T, fun v => (hT v).1, fun v => ?_, ?_⟩
  · have h2 := (hT v).2
    rw [k3_deg v] at h2
    omega
  · exact le_trans hcard (le_trans hsum (by omega))

-- The truncated colors embed into nine labels.
example : ∃ T : Fin 3 → Finset ℕ,
    Nonempty ({c : ℕ // c ∈ Finset.univ.biUnion T} ↪ Fin (3 ^ 2)) := by
  obtain ⟨T, -, -, -, -, hembed⟩ := k3_trunc
  exact ⟨T, hembed⟩

-- The uniform palettes `{1, 2, 3}` satisfy the size condition on `K₃`.
example : ∀ v : Fin 3, (⊤ : SimpleGraph (Fin 3)).degree v + 1 ≤
    ({1, 2, 3} : Finset ℕ).card := by
  intro v
  have h := k3_unif 2 (fun w => by simp [k3_deg w]) v
  rwa [show Finset.Icc 1 (2 + 1) = ({1, 2, 3} : Finset ℕ) from by decide] at h

/-- Vertex `1` is not the deleted vertex `0`. -/
private theorem k3_mem1 : (1 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide

-- The residual palette at vertex `1` after deleting vertex `0` has two colors.
example : (residualPalette (⊤ : SimpleGraph (Fin 3))
    (fun _ => ({0, 1, 2} : Finset ℕ)) ({0} : Finset (Fin 3)) (fun _ => 0)
    1).card = 2 := by decide

/-- After deleting vertex `0`, vertex `1` has one remaining neighbor. -/
private theorem k3_inddeg : ((⊤ : SimpleGraph (Fin 3)).induce
    {v : Fin 3 | v ∉ ({0} : Finset (Fin 3))}).degree ⟨1, k3_mem1⟩ = 1 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  decide

-- The residual palette contains at least the degree-plus-one colors.
example : 2 ≤ (residualPalette (⊤ : SimpleGraph (Fin 3))
    (fun _ => ({0, 1, 2} : Finset ℕ)) ({0} : Finset (Fin 3)) (fun _ => 0)
    1).card := by
  obtain ⟨hresle, -⟩ :=
    k3_res ({0} : Finset (Fin 3)) (fun _ => 0) ⟨1, k3_mem1⟩
  rw [k3_inddeg] at hresle
  omega

-- The residual palette truncates to exactly two colors.
example : ∃ T : Finset ℕ, T ⊆ residualPalette (⊤ : SimpleGraph (Fin 3))
    (fun _ => ({0, 1, 2} : Finset ℕ)) ({0} : Finset (Fin 3)) (fun _ => 0) 1 ∧
    T.card = 2 := by
  obtain ⟨-, T, hTsub, hTcard⟩ :=
    k3_res ({0} : Finset (Fin 3)) (fun _ => 0) ⟨1, k3_mem1⟩
  refine ⟨T, hTsub, ?_⟩
  rw [k3_inddeg] at hTcard
  omega

-- Truncated palettes of the surplus instance keep one color while `{0, 1, 2, 5}` has four.
example : ∃ T : Fin 3 → Finset ℕ, (∀ v, T v ⊆ ({0, 1, 2, 5} : Finset ℕ)) ∧
    (∀ v, (T v).card = (⊥ : SimpleGraph (Fin 3)).degree v + 1) ∧
    (∀ v, (T v).card < (({0, 1, 2, 5} : Finset ℕ)).card) := by
  obtain ⟨T, hT, -, -, -, -⟩ := bot_trunc
  refine ⟨T, fun v => (hT v).1, fun v => (hT v).2, fun v => ?_⟩
  have h2 := (hT v).2
  rw [bot_deg v] at h2
  have h4 : (({0, 1, 2, 5} : Finset ℕ).card) = 4 := by decide
  omega

-- Under the swapped order, the first vertex processed (vertex `2`) gets color `0`.
example : ∃ χ : (⊥ : SimpleGraph (Fin 3)).Coloring ℕ,
    (∀ v, χ v ∈ ({0, 1, 2, 5} : Finset ℕ)) ∧ χ 2 = 0 := by
  obtain ⟨χ, hmem, -, hmin⟩ := bot_greedy (Equiv.swap 0 2)
  refine ⟨χ, hmem, ?_⟩
  have hswap : (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
  have hle := hmin 2 0 (by decide : 0 ∈ ({0, 1, 2, 5} : Finset ℕ)) (by
    intro u _ hlt
    rw [hswap] at hlt
    have h2 := Fin.lt_def.mp hlt
    have h3 : ((Equiv.swap (0 : Fin 3) 2).symm u).val < 0 := h2
    exact absurd h3 (Nat.not_lt_zero _))
  omega

end MathlibExtTest.ComputerScience.DegreePlusOneListColoring
