/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BinomialLaw
public import MathlibExt.GraphTheory.HamiltonCyclePacking.ColourSplit
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LocalLemma

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogQuantile
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseUpper
import Mathlib.Tactic

/-!
# First moments in a sparse random graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/- The expectation of a function of a part of a random set. -/
private theorem ex_inter_eq {α : Type*} [DecidableEq α] (ρ : ℝ) (E : Finset α) : ∀ (A : Finset α)
    (f : Finset α → ℝ), ex E ρ (fun S => f (S ∩ A)) = ex (E ∩ A) ρ f := by
  induction E using Finset.induction_on with
  | empty => intro A f; simp [ex]
  | insert e E he ih =>
    intro A f
    rw [ex_insert he]
    by_cases h : e ∈ A
    · have h1 : insert e E ∩ A = insert e (E ∩ A) := insert_inter_of_mem h
      have h2 : e ∉ E ∩ A := fun h' => he (mem_inter.mp h').1
      rw [h1, ex_insert h2, ih A f]
      have h3 : (fun S : Finset α => f (insert e S ∩ A)) = fun S => (fun S => f (insert e S))
          (S ∩ A) := by
        funext S; rw [insert_inter_of_mem h]
      rw [h3, ih A fun S => f (insert e S)]
    · have h1 : insert e E ∩ A = E ∩ A := insert_inter_of_notMem h
      rw [h1, ← ih A f]
      have h3 : (fun S : Finset α => f (insert e S ∩ A)) = fun S => f (S ∩ A) := by
        funext S; rw [insert_inter_of_notMem h]
      rw [h3]; ring

/-- Restricting a product-weighted subset of `E` to `A ⊆ E` gives the product law on `A` at the
same rate. -/
theorem pr_inter_eq {α : Type*} [DecidableEq α] {E A : Finset α} (hA : A ⊆ E) (ρ : ℝ)
    (P : Finset α → Prop) : pr E ρ (fun S => P (S ∩ A)) = pr A ρ P := by
  classical
  have h := ex_inter_eq ρ E A fun S => if P S then 1 else 0
  rw [inter_eq_right.mpr hA] at h
  rw [pr_eq_ex, pr_eq_ex, ← h]

/-- The expectation of the zero-one indicator is the product weight of the event. -/
theorem ex_ite_eq_pr {α : Type*} (E : Finset α) (ρ : ℝ) (P : Finset α → Prop) [DecidablePred P] :
    ex E ρ (fun S => if P S then (1 : ℝ) else 0) = pr E ρ P := by
  rw [pr_eq_ex]
  exact ex_congr fun S _ => by congr

/-- For `A ⊆ E`, the product weight of selecting at most `t` elements of `A` is `binC #A ρ t`. -/
theorem pr_card_inter_le {α : Type*} [DecidableEq α] {E A : Finset α} (hA : A ⊆ E) (ρ : ℝ) (t : ℕ) :
    pr E ρ (fun S => #(S ∩ A) ≤ t) = binC #A ρ t := by
  rw [pr_inter_eq hA ρ fun S => #S ≤ t, binC_eq_pr]
  let g : ℕ → ℝ := fun i => if i ≤ t then 1 else 0
  have h1 := ex_card_eq A ρ g
  have h2 := ex_card_eq (range #A) ρ g
  rw [card_range] at h2
  rw [← ex_ite_eq_pr, ← ex_ite_eq_pr]
  exact h1.trans h2.symm

/- One element more. -/
private theorem binC_succ_le {m t : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (1 - ρ) * binC m ρ t ≤ binC (m + 1) ρ t := by
  rw [binC_eq_pr, binC_eq_pr, range_add_one, pr_insert (by simp)]
  have h2 : 0 ≤ pr (range m) ρ fun S => #(insert m S) ≤ t := pr_nonneg h0 h1
  have := mul_nonneg h0 h2
  linarith

/- More elements make a small size less likely. -/
private theorem binC_anti {m t j : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    binC (m + j) ρ t ≤ binC m ρ t := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine le_trans ?_ ih
    rw [← add_assoc, binC_eq_pr, binC_eq_pr, range_add_one, pr_insert (by simp)]
    have h2 : pr (range (m + j)) ρ (fun S => #(insert (m + j) S) ≤ t) ≤
        pr (range (m + j)) ρ fun S => #S ≤ t :=
      pr_mono h0 h1 fun S _ h => (card_le_card (subset_insert _ _)).trans h
    have h3 : 0 ≤ 1 - ρ := by linarith
    nlinarith

/- Some elements more. -/
private theorem binC_add_le' {m t j : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1 / 2) :
    binC m ρ t ≤ 2 ^ j * binC (m + j) ρ t := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine ih.trans ?_
    have h2 := binC_succ_le (m := m + j) (t := t) h0 (by linarith : ρ ≤ 1)
    have h3 : 0 ≤ binC (m + j) ρ t := by
      rw [binC_eq_pr]; exact pr_nonneg h0 (by linarith)
    rw [← add_assoc, pow_succ, mul_assoc]
    gcongr
    nlinarith

/-- The pairs from a vertex to the complement of a set. -/
private def outer {n : ℕ} (V : Finset (Fin n)) (y : Fin n) : Finset (Sym2 (Fin n)) :=
  Vᶜ.image fun u => s(y, u)

private theorem card_outer {n : ℕ} (V : Finset (Fin n)) (y : Fin n) : #(outer V y) = n - #V := by
  rw [outer, card_image_of_injective, card_compl, Fintype.card_fin]
  intro u u' h
  rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
  · exact h
  · exact h2.trans h1

private theorem outer_subset {n : ℕ} {V : Finset (Fin n)} {y : Fin n} (hy : y ∈ V) :
    outer V y ⊆ completeBoard n := by
  intro e he
  obtain ⟨u, hu, rfl⟩ := mem_image.mp he
  exact mem_completeBoard.mpr fun h => (mem_compl.mp hu) (h ▸ hy)

/- The outer pairs of different vertices are different. -/
private theorem outer_disjoint {n : ℕ} {V : Finset (Fin n)} {y z : Fin n} (hz : z ∈ V)
    (hyz : y ≠ z) : Disjoint (outer V y) (outer V z) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨u, hu, rfl⟩ := mem_image.mp he
  obtain ⟨w, hw, h⟩ := mem_image.mp he'
  rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact hyz h1.symm
  · exact (mem_compl.mp hu) (h1 ▸ hz)

/- The outer degree is at most the degree. -/
private theorem card_inter_outer_le {n : ℕ} (S : Finset (Sym2 (Fin n))) (V : Finset (Fin n))
    (y : Fin n) :
    #(S ∩ outer V y) ≤ #{u | s(y, u) ∈ S} := by
  have h : S ∩ outer V y ⊆ ({u | s(y, u) ∈ S} : Finset (Fin n)).image fun u => s(y, u) := by
    intro e he
    obtain ⟨h1, h2⟩ := mem_inter.mp he
    obtain ⟨u, -, rfl⟩ := mem_image.mp h2
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h1⟩)
  exact (card_le_card h).trans card_image_le

open Classical in
/-- Under the stated incidence, size and rate hypotheses, the probability of containing `F` while
every vertex in `Y` has degree at most `t` is at most `p ^ #F * (2 ^ c * binC (n - 2) p t) ^ #Y`.
-/
theorem pr_config_le {n t c : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) {V Y : Finset (Fin n)}
    {F : Finset (Sym2 (Fin n))} (hF : F ⊆ completeBoard n) (hFV : ∀ e ∈ F, ∀ v ∈ e, v ∈ V)
    (hY : Y ⊆ V) (hV : #V ≤ c + 2) (hcn : c + 2 ≤ n) :
    pr (completeBoard n) p (fun S => F ⊆ S ∧ ∀ y ∈ Y, #{u | s(y, u) ∈ S} ≤ t) ≤
      p ^ #F * (2 ^ c * binC (n - 2) p t) ^ #Y := by
  have hp1 : p ≤ 1 := by linarith
  have hq0 : 0 ≤ binC (n - 2) p t := by rw [binC_eq_pr]; exact pr_nonneg h0 hp1
  -- one outer degree
  have hone : ∀ y ∈ Y, pr (completeBoard n) p (fun S => #(S ∩ outer V y) ≤ t) ≤
      2 ^ c * binC (n - 2) p t := by
    intro y hy
    rw [pr_card_inter_le (outer_subset (hY hy)), card_outer]
    obtain ⟨j, hj⟩ : ∃ j, n - 2 = n - #V + j ∧ j ≤ c ∨ n - #V = n - 2 + j ∧ 0 < j := by
      rcases Nat.lt_or_ge #V 2 with h | h
      · exact ⟨n - #V - (n - 2), .inr (by omega)⟩
      · exact ⟨n - 2 - (n - #V), .inl (by omega)⟩
    rcases hj with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2]
      refine (binC_add_le' (j := j) h0 h1).trans ?_
      have : 0 ≤ binC (n - #V + j) p t := by rw [binC_eq_pr]; exact pr_nonneg h0 hp1
      gcongr
      norm_num
    · rw [h2]
      exact (binC_anti h0 hp1).trans (le_mul_of_one_le_left hq0 (one_le_pow₀ (by norm_num)))
  -- all outer degrees
  have hall : ∀ Y' ⊆ Y, ex (completeBoard n) p (fun S => (if F ⊆ S then 1 else 0) *
      ∏ y ∈ Y', if #(S ∩ outer V y) ≤ t then (1 : ℝ) else 0) ≤
      p ^ #F * (2 ^ c * binC (n - 2) p t) ^ #Y' := by
    intro Y'
    induction Y' using Finset.induction_on with
    | empty =>
      intro _
      simp only [prod_empty, mul_one, card_empty, pow_zero]
      rw [ex_ite_eq_pr]
      have h2 := pr_cylinder (E := completeBoard n) (ρ := p) hF
        (empty_subset _) (disjoint_empty_right F)
      rw [card_empty, pow_zero, mul_one] at h2
      refine le_trans (le_of_eq ?_) h2.le
      exact pr_congr fun S _ => by simp
    | insert y Y' hy ih =>
      intro hYY
      have hyY : y ∈ Y := hYY (mem_insert_self _ _)
      have h2 := ih ((subset_insert _ _).trans hYY)
      have h3 : ex (completeBoard n) p (fun S => (if F ⊆ S then 1 else 0) *
          ∏ z ∈ insert y Y', if #(S ∩ outer V z) ≤ t then (1 : ℝ) else 0) =
          ex (completeBoard n) p (fun S => ((if F ⊆ S then 1 else 0) *
            ∏ z ∈ Y', if #(S ∩ outer V z) ≤ t then (1 : ℝ) else 0) *
            if #(S ∩ outer V y) ≤ t then (1 : ℝ) else 0) := by
        refine ex_congr fun S _ => ?_
        rw [prod_insert hy]; ring
      rw [h3, ex_mul_of_disjoint (completeBoard n) p (N := F ∪ Y'.biUnion (outer V))
        (M := outer V y) ?_ _ _ ?_ ?_, card_insert_of_notMem hy, pow_succ, ← mul_assoc]
      · have h4 := hone y hyY
        rw [ex_ite_eq_pr]
        have h5 : 0 ≤ pr (completeBoard n) p (fun S => #(S ∩ outer V y) ≤ t) := pr_nonneg h0 hp1
        have h6 : 0 ≤ p ^ #F * (2 ^ c * binC (n - 2) p t) ^ #Y' := by positivity
        gcongr
      · rw [disjoint_union_left, disjoint_biUnion_left]
        refine ⟨?_, fun z hz => outer_disjoint (hY hyY)
          fun h => hy (h ▸ hz)⟩
        rw [disjoint_left]
        intro e he he'
        obtain ⟨u, hu, rfl⟩ := mem_image.mp he'
        exact (mem_compl.mp hu) (hFV _ he u (Sym2.mem_mk_right _ _))
      · intro S
        have h4 : F ⊆ S ∩ (F ∪ Y'.biUnion (outer V)) ↔ F ⊆ S :=
          ⟨fun h => h.trans inter_subset_left, fun h => subset_inter h subset_union_left⟩
        rw [if_congr h4 rfl rfl]
        congr 1
        refine prod_congr rfl fun z hz => ?_
        rw [inter_assoc, inter_eq_right.mpr ((subset_biUnion_of_mem (outer V) hz).trans
          subset_union_right)]
      · intro S
        rw [inter_assoc, inter_self]
  refine le_trans ?_ (hall Y Subset.rfl)
  rw [pr_eq_ex]
  refine ex_mono h0 hp1 fun S _ => ?_
  by_cases h : F ⊆ S ∧ ∀ y ∈ Y, #{u | s(y, u) ∈ S} ≤ t
  · rw [ite_eq_left h, ite_eq_left h.1, one_mul]
    refine le_of_eq (Eq.symm (prod_eq_one fun y hy => ite_eq_left ?_))
    exact (card_inter_outer_le S V y).trans (h.2 y hy)
  · rw [ite_eq_right h]
    refine mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun y _ => ?_)
    split_ifs <;> norm_num

end MathlibExt.GraphTheory.HamiltonCyclePacking
