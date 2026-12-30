/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.FewCycles

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Choosing an arc in every cycle of many permutations with small loads
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {V : Type*}

/-- If each cycle contains a vertex satisfying `good`, there is a set containing exactly one such
representative per cycle. -/
theorem exists_cycle_representatives [Finite V] (σ : Equiv.Perm V) (good : V → Prop)
    (hgood : ∀ v, ∃ x, σ.SameCycle v x ∧ good x) :
    ∃ Ds : Finset V, (∀ v, ∃ x ∈ Ds, σ.SameCycle v x) ∧ OnDistinctCycles σ Ds ∧
      ∀ x ∈ Ds, good x := by
  classical
  let := Fintype.ofFinite V
  let K : V → Finset V := fun v => {x | σ.SameCycle v x}
  let g : Finset V → V → V := fun K v₀ => if h : ∃ x ∈ K, good x then h.choose else v₀
  have hK : ∀ v v', σ.SameCycle v v' → K v = K v' := fun v v' h => by
    ext x
    simp only [K, mem_filter, mem_univ, true_and]
    exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  have hex : ∀ v, ∃ x ∈ K v, good x := fun v => by
    obtain ⟨x, h1, h2⟩ := hgood v
    exact ⟨x, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩
  let f : V → V := fun v => (hex v).choose
  have hf1 : ∀ v, σ.SameCycle v (f v) := fun v => (mem_filter.mp (hex v).choose_spec.1).2
  have hf2 : ∀ v, good (f v) := fun v => (hex v).choose_spec.2
  have hf3 : ∀ v v', σ.SameCycle v v' → f v = f v' := by
    intro v v' h
    have h1 := hK v v' h
    simp only [f]
    congr 1
    ext x
    rw [h1]
  refine ⟨univ.image f, fun v => ⟨f v, mem_image_of_mem _ (mem_univ _), hf1 v⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨v, -, rfl⟩ := mem_image.mp hx
    obtain ⟨v', -, rfl⟩ := mem_image.mp hy
    exact hf3 v v' ((hf1 v).trans (hxy.trans (hf1 v').symm))
  · intro x hx
    obtain ⟨v, -, rfl⟩ := mem_image.mp hx
    exact hf2 v

variable [Fintype V] [DecidableEq V]

/- One arc in every cycle with small weights. -/
private theorem exists_designated_step (σ : Equiv.Perm V) (hσ : ∀ x, σ x ≠ x)
    (hσ2 : ∀ x, σ (σ x) ≠ x)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) {a : ℝ} (ha : 0 ≤ a) :
    ∃ Ds : Finset V, (∀ v, ∃ x ∈ Ds, σ.SameCycle v x) ∧ OnDistinctCycles σ Ds ∧
      ∑ v, w v * (1 + a * ((if v ∈ Ds then 1 else 0) + if σ⁻¹ v ∈ Ds then 1 else 0)) ≤
        (1 + 2 / 3 * a) * ∑ v, w v := by
  classical
  let K : V → Finset V := fun v => {x | σ.SameCycle v x}
  have hKσ : ∀ v x, σ x ∈ K v ↔ x ∈ K v := fun v x => by simp [K, Equiv.Perm.sameCycle_apply_right]
  have hself : ∀ v, v ∈ K v := fun v => mem_filter.mpr ⟨mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
  -- the average cost of an arc
  have havg : ∀ v, ∃ x, σ.SameCycle v x ∧
      w x + w (σ x) ≤ 2 / 3 * ∑ y ∈ K x, w y := by
    intro v
    have h3 : 3 ≤ #(K v) := by
      have h1 : ({v, σ v, σ (σ v)} : Finset V) ⊆ K v := by
        intro y hy
        rw [mem_insert, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl
        · exact hself y
        · exact (hKσ _ _).mpr (hself v)
        · exact (hKσ _ _).mpr ((hKσ _ _).mpr (hself v))
      have h2 : #({v, σ v, σ (σ v)} : Finset V) = 3 := by
        rw [card_eq_three]
        exact ⟨v, σ v, σ (σ v), (hσ v).symm, (hσ2 v).symm, (hσ (σ v)).symm, rfl⟩
      rw [← h2]; exact card_le_card h1
    have hsum : ∑ x ∈ K v, (w x + w (σ x)) = 2 * ∑ y ∈ K v, w y := by
      rw [sum_add_distrib]
      have h1 : ∑ x ∈ K v, w (σ x) = ∑ y ∈ K v, w y := by
        refine sum_nbij (fun x => σ x) (fun x hx => (hKσ v x).mpr hx)
          (fun x _ y _ h => σ.injective h)
          (fun y hy => ?_) fun _ _ => rfl
        refine ⟨σ⁻¹ y, ?_, σ.apply_symm_apply y⟩
        have h2 : σ (σ⁻¹ y) = y := σ.apply_symm_apply y
        rw [mem_coe, ← hKσ, h2]; exact hy
      rw [h1]; ring
    have hW0 : 0 ≤ ∑ y ∈ K v, w y := sum_nonneg fun y _ => hw y
    obtain ⟨x, hx, hxc⟩ : ∃ x ∈ K v, w x + w (σ x) ≤ 2 / 3 * ∑ y ∈ K v, w y := by
      by_contra hno
      push Not at hno
      have h1 := sum_lt_sum_of_nonempty ⟨v, hself v⟩ hno
      rw [hsum, sum_const, nsmul_eq_mul] at h1
      have h4 : (3 : ℝ) ≤ #(K v) := by exact_mod_cast h3
      nlinarith
    have hxv := (mem_filter.mp hx).2
    refine ⟨x, hxv, ?_⟩
    have : K x = K v := by
      ext y
      simp only [K, mem_filter, mem_univ, true_and]
      exact ⟨fun h => hxv.trans h, fun h => hxv.symm.trans h⟩
    rw [this]; exact hxc
  obtain ⟨Ds, h1, h2, h3⟩ := exists_cycle_representatives σ _ havg
  refine ⟨Ds, h1, h2, ?_⟩
  have h4 : ∑ v, w v * (1 + a * ((if v ∈ Ds then 1 else 0) + if σ⁻¹ v ∈ Ds then 1 else 0)) =
      ∑ v, w v + a * ∑ x ∈ Ds, (w x + w (σ x)) := by
    have h5 : ∑ v, w v * (if v ∈ Ds then (1 : ℝ) else 0) = ∑ x ∈ Ds, w x := by
      simp only [mul_ite, mul_one, mul_zero]
      rw [sum_ite_mem, univ_inter]
    have h6 : ∑ v, w v * (if σ⁻¹ v ∈ Ds then (1 : ℝ) else 0) = ∑ x ∈ Ds, w (σ x) := by
      rw [← Equiv.sum_comp σ]
      have h7 : ∀ x, σ⁻¹ (σ x) = x := fun x => σ.symm_apply_apply x
      simp only [h7, mul_ite, mul_one, mul_zero]
      rw [sum_ite_mem, univ_inter]
    rw [sum_add_distrib, ← h5, ← h6, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by ring
  have h5 : ∑ x ∈ Ds, (w x + w (σ x)) ≤ 2 / 3 * ∑ v, w v := by
    refine (sum_le_sum h3).trans ?_
    rw [← mul_sum, ← sum_biUnion]
    · exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun v _ _ => hw v) (by norm_num)
    · intro x hx y hy hxy
      rw [Function.onFun, disjoint_left]
      intro z hz hz'
      exact hxy (h2 x hx y hy ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm))
  rw [h4]
  have := mul_le_mul_of_nonneg_left h5 ha
  linarith

/-- For the stated family of permutations without short cycles, one can designate one arc per cycle
with the given uniform bound on the number of designated endpoints at each vertex. -/
theorem exists_designated_family {n : ℕ} (hn : 0 < n) (r : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (hσ : ∀ i < r, ∀ x, σ i x ≠ x) (hσ2 : ∀ i < r, ∀ x, σ i (σ i x) ≠ x) :
    ∃ Ds : ℕ → Finset (Fin n), (∀ i < r, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x) ∧
      (∀ i < r, OnDistinctCycles (σ i) (Ds i)) ∧
      ∀ v, ((∑ i ∈ range r, ((if v ∈ Ds i then 1 else 0) +
        if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ) : ℝ) ≤ 73 / 100 * r + 10 * Real.log n := by
  classical
  suffices h : ∃ Ds : ℕ → Finset (Fin n), (∀ i < r, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x) ∧
      (∀ i < r, OnDistinctCycles (σ i) (Ds i)) ∧
      ∑ v, Real.exp (1 / 10 * ((∑ i ∈ range r, ((if v ∈ Ds i then 1 else 0) +
        if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ) : ℝ)) ≤ n * (1 + 2 / 3 * (11 / 100)) ^ r by
    obtain ⟨Ds, h1, h2, h3⟩ := h
    refine ⟨Ds, h1, h2, fun v => ?_⟩
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 := (single_le_sum (f := fun v => Real.exp (1 / 10 * ((∑ i ∈ range r,
      ((if v ∈ Ds i then 1 else 0) + if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ) : ℝ)))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ v)).trans h3
    have h5 : (1 + 2 / 3 * (11 / 100) : ℝ) ^ r ≤ Real.exp (73 / 1000 * r) := by
      have h6 : (1 + 2 / 3 * (11 / 100) : ℝ) ≤ Real.exp (73 / 1000) := by
        have h7 := Real.quadratic_le_exp_of_nonneg (x := 73 / 1000) (by norm_num)
        refine le_trans ?_ h7
        norm_num
      calc (1 + 2 / 3 * (11 / 100) : ℝ) ^ r ≤ Real.exp (73 / 1000) ^ r := by gcongr
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have h6 : Real.exp (1 / 10 * ((∑ i ∈ range r, ((if v ∈ Ds i then 1 else 0) +
        if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ) : ℝ)) ≤
        Real.exp (Real.log n + 73 / 1000 * r) := by
      rw [Real.exp_add, Real.exp_log hn0]
      exact h4.trans (by gcongr)
    have h7 := Real.exp_le_exp.mp h6
    linarith
  induction r with
  | zero => exact ⟨fun _ => ∅, by simp, by simp, by simp⟩
  | succ r ih =>
    obtain ⟨Ds, h1, h2, h3⟩ := ih (fun i hi => hσ i (by omega)) fun i hi => hσ2 i (by omega)
    set L : Fin n → ℕ := fun v => ∑ i ∈ range r, ((if v ∈ Ds i then 1 else 0) +
      if (σ i)⁻¹ v ∈ Ds i then 1 else 0) with hL
    obtain ⟨D, d1, d2, d3⟩ := exists_designated_step (σ r) (hσ r (by omega)) (hσ2 r (by omega))
      (fun v => Real.exp (1 / 10 * (L v : ℝ))) (fun v => (Real.exp_pos _).le) (a := 11 / 100)
      (by norm_num)
    let Ds' : ℕ → Finset (Fin n) := fun i => if i = r then D else Ds i
    have e1 : ∀ i < r, Ds' i = Ds i := fun i hi => ite_eq_right (by omega)
    have e2 : Ds' r = D := ite_eq_left rfl
    refine ⟨Ds', fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [e1 i h]; exact h1 i h
      · rw [e2]; exact d1
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · rw [e1 i h]; exact h2 i h
      · rw [e2]; exact d2
    · have hexp : Real.exp (1 / 10) ≤ 1 + 11 / 100 := by
        have h4 := abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := 1 / 10) (by norm_num [abs_le]))
        have h5 := h4.2
        norm_num at h5 ⊢
        linarith
      have h4 : ∀ v, Real.exp (1 / 10 * ((∑ i ∈ range (r + 1), ((if v ∈ Ds' i then 1 else 0) +
          if (σ i)⁻¹ v ∈ Ds' i then 1 else 0) : ℕ) : ℝ)) ≤
          Real.exp (1 / 10 * (L v : ℝ)) * (1 + 11 / 100 * ((if v ∈ D then 1 else 0) +
            if (σ r)⁻¹ v ∈ D then 1 else 0)) := by
        intro v
        have h5 : ∑ i ∈ range (r + 1), ((if v ∈ Ds' i then 1 else 0) +
            if (σ i)⁻¹ v ∈ Ds' i then 1 else 0) =
            L v + ((if v ∈ D then 1 else 0) + if (σ r)⁻¹ v ∈ D then 1 else 0) := by
          rw [sum_range_succ, e2]
          congr 1
          exact sum_congr rfl fun i hi => by rw [e1 i (mem_range.mp hi)]
        rw [h5]
        push_cast
        rw [mul_add, Real.exp_add]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        by_cases c1 : v ∈ D <;> by_cases c2 : (σ r)⁻¹ v ∈ D
        · -- impossible: the two ends of an arc lie on one cycle
          exfalso
          have h6 : (σ r) ((σ r)⁻¹ v) = v := (σ r).apply_symm_apply v
          have h7 : (σ r).SameCycle ((σ r)⁻¹ v) v := ⟨1, by rw [zpow_one, h6]⟩
          have h8 := d2 _ c2 _ c1 h7
          exact hσ r (by omega) v (by rw [h8] at h6; exact h6)
        · simp only [c1, c2, ite_true, ite_false]; norm_num at hexp ⊢; exact hexp
        · simp only [c1, c2, ite_true, ite_false]; norm_num at hexp ⊢; exact hexp
        · simp only [c1, c2, ite_false]; norm_num
      refine (sum_le_sum fun v _ => h4 v).trans (d3.trans ?_)
      rw [pow_succ]
      calc (1 + 2 / 3 * (11 / 100)) * ∑ v, Real.exp (1 / 10 * (L v : ℝ)) ≤
          (1 + 2 / 3 * (11 / 100)) * (n * (1 + 2 / 3 * (11 / 100)) ^ r) := by gcongr
        _ = _ := by ring

end MathlibExt.GraphTheory.HamiltonCyclePacking
