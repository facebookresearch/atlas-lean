/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.InitialSquareTail
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Re-index the coordinate probes of the retention experiment by the actual marked labels.
No expectation or independence assertion replaces the pointwise equalities. -/

@[expose] public section

namespace FourFiveColouring

namespace InitialStars

open Finset MarkedTriangleIncidence MarkedTriangleDegrees RootInitialization MergedPalette
open MathlibExt.Probability.Combinatorics.RandomSubset

private theorem indicator {V C : Type*} [DecidableEq V] [DecidableEq C] (g : Label V C)
    (ρ : V × C → Bool) [Decidable (Kept ρ g)] :
    pattern (keptCopies g.triangle g.mark g.primary g.secondary) (g.mark,g.secondary) ρ =
      if Kept ρ g then 1 else 0 := by
  classical
  let a := (g.mark,g.secondary)
  let S := (chart V C).copies g
  have eq : ρ ∈ containsEvent S \ containsEvent (insert a S) ↔ Kept ρ g := by
    change (∀ x ∈ S, ρ x = true) ∧ ¬ (∀ x ∈ insert a S, ρ x = true) ↔ _
    simp only [forall_mem_insert, Kept]
    cases h : ρ a <;> simp [S]
  change (containsEvent S \ containsEvent (insert a S)).indicator 1 ρ = _
  simp only [Set.indicator_apply, Pi.one_apply, eq]

private noncomputable def cell {V C : Type*} [DecidableEq V] [DecidableEq C] (g : Label V C)
    (T : Finset V) (a : V) (i j : C) : ℝ :=
  if g.triangle = T ∧ g.mark = a ∧ g.primary = i ∧ g.secondary = j then 1 else 0

private theorem entry {V C : Type*} [Fintype (Label V C)] [DecidableEq V] [DecidableEq C]
    (ρ : V × C → Bool) (T : Finset V) (a : V) (i j : C)
    (ht : T.card = 3) (ha : a ∈ T) (ne : i ≠ j) :
    pattern (keptCopies T a i j) (a,j) ρ = ∑ g ∈ base ρ, cell g T a i j := by
  classical
  let z : Label V C := ⟨T,a,i,j,ht,ha,ne⟩
  have el (g : Label V C) : cell g T a i j = if g = z then 1 else 0 := by
    rcases g with ⟨T',a',i',j',_,_,_⟩; simp [cell,z]
  simp_rw [el]; rw [sum_ite_eq']
  have h := indicator z ρ
  by_cases live : Kept ρ z
  · rw [ite_eq_left live] at h
    have hz : z ∈ base ρ := mem_filter.mpr ⟨mem_univ _,live⟩
    simpa [hz] using h
  · rw [ite_eq_right live] at h
    have hz : z ∉ base ρ := fun h => live (mem_filter.mp h).2
    simpa [hz] using h

private theorem all_colours {V C : Type*} [Fintype C] [DecidableEq V] [DecidableEq C]
    (g : Label V C) (T : Finset V) (a : V) :
    (∑ i : C, ∑ j ∈ univ.erase i, cell g T a i j) =
      if g.triangle = T ∧ g.mark = a then 1 else 0 := by
  classical
  have inner (i : C) : (∑ j ∈ univ.erase i, cell g T a i j) =
      if g.triangle = T ∧ g.mark = a ∧ g.primary = i then 1 else 0 := by
    by_cases h : g.triangle = T ∧ g.mark = a ∧ g.primary = i
    · obtain ⟨ht,ha,rfl⟩ := h
      simp only [cell, ht, ha, true_and, ite_true, sum_ite_eq, mem_erase, mem_univ, and_true]
      exact ite_eq_left g.different.symm
    · have hh (j : C) : ¬(g.triangle = T ∧ g.mark = a ∧ g.primary = i ∧ g.secondary = j) :=
        fun hh => h ⟨hh.1,hh.2.1,hh.2.2.1⟩
      simp [cell, hh, h]
  simp_rw [inner]
  by_cases h : g.triangle = T ∧ g.mark = a
  · simp only [h.1, h.2, true_and, ite_true, sum_ite_eq, mem_univ]
  · have hh (i : C) : ¬(g.triangle = T ∧ g.mark = a ∧ g.primary = i) := fun hh => h ⟨hh.1,hh.2.1⟩
    simp [hh, h]

/-- **Identifying the actual graph-edge star.** For every retention pattern and two-element vertex
set $U$, the graph-edge probe is the cardinality of the star of $U$ in the retained catalogue.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem edge {V C : Type*} [Fintype V] [Fintype C] [Fintype (Label V C)] [DecidableEq V]
    [DecidableEq C] (ρ : V × C → Bool) (U : Finset V) (hu : U.card = 2) :
    edgeDegree U ρ = ((CoordinateStar.star (base ρ) (.inl U)).card : ℝ) := by
  classical
  let B := base ρ
  have expand (w : V) (hw : w ∈ univ \ U) :
      (∑ a ∈ insert w U, ∑ i : C, ∑ j ∈ univ.erase i,
        pattern (keptCopies (insert w U) a i j) (a,j) ρ) =
      ∑ g ∈ B, ∑ a ∈ insert w U, ∑ i : C, ∑ j ∈ univ.erase i, cell g (insert w U) a i j := by
    rw [sum_comm (s := B) (t := insert w U)]; apply sum_congr rfl; intro a ha
    rw [sum_comm (s := B) (t := univ)]; apply sum_congr rfl; intro i _
    rw [sum_comm (s := B) (t := univ.erase i)]; apply sum_congr rfl; intro j hj
    exact entry ρ _ _ _ _ (by rw [card_insert_of_notMem (mem_sdiff.mp hw).2,hu]) ha
      (mem_erase.mp hj).1.symm
  have one (g : Label V C) (T : Finset V) : (∑ a ∈ T, ∑ i : C, ∑ j ∈ univ.erase i, cell g T a i j) =
      if g.triangle = T then 1 else 0 := by
    simp_rw [all_colours]
    by_cases eq : g.triangle = T
    · simp [eq, eq ▸ g.inside]
    · simp [eq]
  have choice (g : Label V C) : ((univ \ U).filter fun w => g.triangle = insert w U).card =
      if U ⊆ g.triangle then 1 else 0 := by
    split
    · rename_i sub
      obtain ⟨w, eq⟩ := card_eq_one.mp (show (g.triangle \ U).card = 1 by
        rw [card_sdiff_of_subset sub,g.three,hu])
      have ww := mem_sdiff.mp (show w ∈ g.triangle \ U from eq ▸ mem_singleton_self _)
      have tri : g.triangle = insert w U := by
        rw [← singleton_union, ← eq, sdiff_union_of_subset sub]
      have row : (univ \ U).filter (fun v => g.triangle = insert v U) = {w} := by
        apply eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_univ _,ww.2⟩,tri⟩,?_⟩
        intro v hv; obtain ⟨hin, hv⟩ := mem_filter.mp hv
        exact mem_singleton.mp (eq ▸ mem_sdiff.mpr ⟨hv ▸ mem_insert_self ..,(mem_sdiff.mp hin).2⟩)
      rw [row,card_singleton]
    · rename_i h; exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun v hv =>
        h ((mem_filter.mp hv).2 ▸ subset_insert ..))
  unfold edgeDegree
  rw [sum_congr rfl expand, sum_comm]
  simp_rw [one, sum_boole, choice]
  simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_boole]
  congr 1
  congr 1
  ext g
  simp [CoordinateStar.star, B, support_eq, gadgetSupport, hu]

private theorem marks {V C : Type*} [DecidableEq V] [DecidableEq C] (g : Label V C) (T A : Finset V)
    (i j : C) : (∑ a ∈ A, cell g T a i j) =
      if g.triangle = T ∧ g.mark ∈ A ∧ g.primary = i ∧ g.secondary = j then 1 else 0 := by
  by_cases hT : g.triangle = T <;> by_cases hi : g.primary = i <;> by_cases hj : g.secondary = j <;>
    simp only [cell, hT, hi, hj, and_true, and_false, false_and, true_and, ite_false,
      sum_const_zero, sum_ite_eq]

private theorem colours_at {V C : Type*} [Fintype C] [DecidableEq V] [DecidableEq C]
    (g : Label V C) (x : V) (U : Finset V) (hx : x ∉ U) (i : C) :
    (∑ j ∈ univ.erase i, ((∑ a ∈ insert x U, cell g (insert x U) a i j) +
      ∑ a ∈ U, cell g (insert x U) a j i)) =
    if g.triangle = insert x U ∧ (g.primary = i ∨ g.secondary = i ∧ g.mark ≠ x) then 1 else 0 := by
  simp_rw [marks]
  by_cases hT : g.triangle = insert x U
  · have hm : g.mark ∈ insert x U := hT ▸ g.inside
    have hmu : g.mark ∈ U ↔ g.mark ≠ x := ⟨fun h eq => hx (eq ▸ h), (mem_insert.mp hm).resolve_left⟩
    rw [sum_add_distrib]
    simp only [ hT, hm, true_and, ite_and, sum_ite_irrel, sum_const_zero, sum_ite_eq,
      mem_erase, mem_univ, and_true]
    have distinct := g.different
    by_cases hp : g.primary = i <;> by_cases hs : g.secondary = i <;> by_cases mk : g.mark = x <;>
      simp_all
  · simp [hT]

/-- **Identifying the actual copy star.** For every retention pattern and vertex-colour pair
$(x,i)$, its unforced degree count equals the cardinality of the star of $(x,i)$ in the retained
catalogue.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem copy {V C : Type*} [Fintype V] [Fintype C] [Fintype (Label V C)] [DecidableEq V]
    [DecidableEq C] (ρ : V × C → Bool) (x : V) (i : C) :
    copyDegree x i ρ = ((CoordinateStar.star (base ρ) (.inr (x,i))).card : ℝ) := by
  classical
  let J := (univ.erase x).powersetCard 2
  let B := base ρ
  have outside (U : Finset V) (hU : U ∈ J) : x ∉ U := fun h =>
    (notMem_erase x univ) ((mem_powersetCard.mp hU).1 h)
  have expand (U : Finset V) (hU : U ∈ J) (j : C) (hj : j ∈ univ.erase i) :
      ((∑ a ∈ insert x U, pattern (keptCopies (insert x U) a i j) (a,j) ρ) +
        ∑ a ∈ U, pattern (keptCopies (insert x U) a j i) (a,i) ρ) =
      ∑ g ∈ B, ((∑ a ∈ insert x U, cell g (insert x U) a i j) +
        ∑ a ∈ U, cell g (insert x U) a j i) := by
    have hc : (insert x U).card = 3 := by
      rw [card_insert_of_notMem (outside U hU), (mem_powersetCard.mp hU).2]
    rw [sum_add_distrib, sum_comm (s := B) (t := insert x U), sum_comm (s := B) (t := U)]
    exact congrArg₂ (· + ·) (sum_congr rfl fun a ha =>
      entry ρ _ a i j hc ha (mem_erase.mp hj).1.symm)
      (sum_congr rfl fun a ha => entry ρ _ a j i hc (mem_insert_of_mem ha) (mem_erase.mp hj).1)
  let yes (g : Label V C) := g.primary = i ∨ g.secondary = i ∧ g.mark ≠ x
  have test (g : Label V C) : (∑ U ∈ J, if g.triangle = insert x U ∧ yes g then (1 : ℝ) else 0) =
      if (x,i) ∈ (chart V C).copies g then 1 else 0 := by
    have cond : (x,i) ∈ (chart V C).copies g ↔ x ∈ g.triangle ∧ yes g := by
      simp only [chart, keptCopies, mem_union, mem_product, mem_singleton, mem_erase, yes]; tauto
    have iff' (U : Finset V) (hU : U ∈ J) : g.triangle = insert x U ↔
        x ∈ g.triangle ∧ g.triangle.erase x = U := by
      constructor
      · rintro he; rw [he, erase_insert (outside U hU)]; simp
      · rintro ⟨hx, rfl⟩; exact (insert_erase hx).symm
    by_cases h : x ∈ g.triangle ∧ yes g
    · have mem : g.triangle.erase x ∈ J := mem_powersetCard.mpr ⟨fun y hy => mem_erase.mpr
        ⟨(mem_erase.mp hy).1,mem_univ _⟩, by rw [card_erase_of_mem h.1, g.three]⟩
      rw [ite_eq_left (cond.mpr h)]
      have eq (U : Finset V) (hU : U ∈ J) : (g.triangle = insert x U ∧ yes g) ↔
          g.triangle.erase x = U := by
        rw [iff' U hU]; tauto
      calc
        _ = ∑ U ∈ J, (if g.triangle.erase x = U then (1 : ℝ) else 0) :=
          sum_congr rfl fun U hU => if_congr (eq U hU) rfl rfl
        _ = _ := by rw [sum_ite_eq, ite_eq_left mem]
    · rw [ite_eq_right (mt cond.mp h)]
      apply sum_eq_zero; intro U hU
      exact ite_eq_right fun hh => h ⟨((iff' U hU).mp hh.1).1,hh.2⟩
  have block (U : Finset V) (hU : U ∈ J) := (sum_congr rfl (expand U hU)).trans
    ((sum_comm (s := univ.erase i) (t := B)).trans (sum_congr rfl fun g _ =>
      colours_at g x U (outside U hU) i))
  unfold copyDegree
  rw [sum_congr rfl block, sum_comm]
  change (∑ g ∈ B, ∑ U ∈ J, if g.triangle = insert x U ∧ yes g then (1 : ℝ) else 0) = _
  simp_rw [test]; rw [sum_boole]
  congr 1; congr 1; ext g
  simp [B, CoordinateStar.star, TriangleIncidence.Chart.support]

end InitialStars

end FourFiveColouring
