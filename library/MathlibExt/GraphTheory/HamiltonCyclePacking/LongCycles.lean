/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Designate

import Mathlib.Tactic

/-!
# One arc in every long cycle with small loads
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/- One arc in every long cycle, chosen by weights. Every cycle that does not meet `F` has at
least `q` arcs in the allowed set `good`. -/
private theorem exists_long_step (σ : Equiv.Perm V) (F good : Finset V) (hF : OnDistinctCycles σ F)
    {q : ℕ} (hq : 0 < q) (hgood : ∀ v, (∃ x ∈ F, σ.SameCycle v x) ∨
      q ≤ #(@Finset.filter V (σ.SameCycle v) (fun _ => Classical.propDecidable _) good))
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) {a : ℝ} (ha : 0 ≤ a) :
    ∃ N : Finset V, OnDistinctCycles σ (F ∪ N) ∧ (∀ v, ∃ x ∈ F ∪ N, σ.SameCycle v x) ∧ N ⊆ good ∧
      ∑ v, w v * (1 + a * ((if v ∈ N then 1 else 0) + if σ⁻¹ v ∈ N then 1 else 0)) ≤
        (1 + 2 / q * a) * ∑ v, w v := by
  let K : V → Finset V := fun v => {x | σ.SameCycle v x}
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  -- the best arc of a cycle
  let best : V → Prop := fun x => x ∈ F ∨ (x ∈ good ∧ (¬ ∃ z ∈ F, σ.SameCycle x z) ∧
    w x + w (σ x) ≤ 2 / q * ∑ y ∈ K x, w y)
  have hbest : ∀ v, ∃ x, σ.SameCycle v x ∧ best x := by
    intro v
    by_cases h : ∃ x ∈ F, σ.SameCycle v x
    · obtain ⟨x, h1, h2⟩ := h
      exact ⟨x, h2, .inl h1⟩
    · have h1 : q ≤ #{y ∈ good | σ.SameCycle v y} :=
        ((hgood v).resolve_left h).trans (le_of_eq (by congr!))
      by_contra hno
      push Not at hno
      have h2 : ∀ x ∈ ({y ∈ good | σ.SameCycle v y} : Finset V),
          2 / q * ∑ y ∈ K v, w y < w x + w (σ x) := by
        intro x hx
        obtain ⟨h3, h4⟩ := mem_filter.mp hx
        have h5 := hno x h4
        simp only [best, not_or, not_and, not_le] at h5
        have h6 := h5.2 h3 fun ⟨z, hz, hz'⟩ => h ⟨z, hz, h4.trans hz'⟩
        have h7 : K x = K v := by
          ext y
          simp only [K, mem_filter, mem_univ, true_and]
          exact ⟨fun h' => h4.trans h', fun h' => h4.symm.trans h'⟩
        rwa [h7] at h6
      have hne : ({y ∈ good | σ.SameCycle v y} : Finset V).Nonempty := card_pos.mp (by omega)
      have h3 := sum_lt_sum_of_nonempty hne h2
      rw [sum_const, nsmul_eq_mul, sum_add_distrib] at h3
      have hK0 : 0 ≤ ∑ y ∈ K v, w y := sum_nonneg fun y _ => hw y
      have h4 : ∑ x ∈ good with σ.SameCycle v x, w x ≤ ∑ y ∈ K v, w y :=
        sum_le_sum_of_subset_of_nonneg (fun x hx => mem_filter.mpr
          ⟨mem_univ _, (mem_filter.mp hx).2⟩) fun y _ _ => hw y
      have h5 : ∑ x ∈ good with σ.SameCycle v x, w (σ x) ≤ ∑ y ∈ K v, w y := by
        rw [← sum_image (f := w) (g := fun x => σ x) (fun x _ y _ h => σ.injective h)]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun y _ _ => hw y
        obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
        exact mem_filter.mpr ⟨mem_univ _,
          (Equiv.Perm.sameCycle_apply_right).mpr (mem_filter.mp hz).2⟩
      have h6 : 2 * ∑ y ∈ K v, w y ≤
          #{y ∈ good | σ.SameCycle v y} * (2 / q * ∑ y ∈ K v, w y) := by
        have h7 : (q : ℝ) ≤ #{y ∈ good | σ.SameCycle v y} := by exact_mod_cast h1
        calc 2 * ∑ y ∈ K v, w y = q * (2 / q * ∑ y ∈ K v, w y) := by field_simp
          _ ≤ _ := by gcongr
      linarith
  obtain ⟨R, r1, r2, r3⟩ := exists_cycle_representatives σ best hbest
  -- the chosen arcs outside `F`
  set N : Finset V := {x ∈ R | ¬ ∃ z ∈ F, σ.SameCycle x z} with hN
  have hNb : ∀ x ∈ N, x ∈ good ∧ w x + w (σ x) ≤ 2 / q * ∑ y ∈ K x, w y := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp hx
    rcases r3 x h1 with h3 | h3
    · exact absurd ⟨x, h3, Equiv.Perm.SameCycle.refl _ _⟩ h2
    · exact ⟨h3.1, h3.2.2⟩
  refine ⟨N, ?_, fun v => ?_, fun x hx => (hNb x hx).1, ?_⟩
  · intro x hx y hy hxy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hF x hx y hy hxy
    · exact absurd ⟨x, hx, hxy.symm⟩ (mem_filter.mp hy).2
    · exact absurd ⟨y, hy, hxy⟩ (mem_filter.mp hx).2
    · exact r2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
  · by_cases h : ∃ x ∈ F, σ.SameCycle v x
    · obtain ⟨x, h1, h2⟩ := h
      exact ⟨x, mem_union_left _ h1, h2⟩
    · obtain ⟨x, h1, h2⟩ := r1 v
      exact ⟨x, mem_union_right _ (mem_filter.mpr
        ⟨h1, fun ⟨z, hz, hz'⟩ => h ⟨z, hz, h2.trans hz'⟩⟩), h2⟩
  · have e1 : ∑ v, w v * (1 + a * ((if v ∈ N then 1 else 0) + if σ⁻¹ v ∈ N then 1 else 0)) =
        ∑ v, w v + a * ∑ x ∈ N, (w x + w (σ x)) := by
      have h1 : ∑ v, w v * (if σ⁻¹ v ∈ N then (1 : ℝ) else 0) = ∑ x ∈ N, w (σ x) := by
        rw [← Equiv.sum_comp σ]
        have h3 : ∀ x, σ⁻¹ (σ x) = x := fun x => σ.symm_apply_apply x
        simp only [h3, mul_ite, mul_one, mul_zero]
        rw [sum_ite_mem, univ_inter]
      have h2 : ∑ v, w v * (if v ∈ N then (1 : ℝ) else 0) = ∑ x ∈ N, w x := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [sum_ite_mem, univ_inter]
      rw [sum_add_distrib, ← h1, ← h2, ← sum_add_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun v _ => by ring
    rw [e1]
    have e2 : ∑ x ∈ N, (w x + w (σ x)) ≤ 2 / q * ∑ v, w v := by
      calc ∑ x ∈ N, (w x + w (σ x)) ≤ ∑ x ∈ N, 2 / q * ∑ y ∈ K x, w y :=
            sum_le_sum fun x hx => (hNb x hx).2
        _ = 2 / q * ∑ y ∈ N.biUnion K, w y := by
            rw [← mul_sum, sum_biUnion]
            intro x hx y hy hxy
            rw [Function.onFun, disjoint_left]
            intro z hz hz'
            exact hxy (r2 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
              ((mem_filter.mp hz).2.trans (mem_filter.mp hz').2.symm))
        _ ≤ _ := by
            exact mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hw y) (by positivity)
    calc ∑ v, w v + a * ∑ x ∈ N, (w x + w (σ x)) ≤ ∑ v, w v + a * (2 / q * ∑ v, w v) := by gcongr
      _ = _ := by ring

open Classical in
/-- For fixed-point-free permutations on a nonempty set, suppose `F i` meets each cycle at most
once and each cycle it misses has at least `q > 0` eligible vertices. For `lam > 0`, one can
designate one vertex per cycle from `F i` or `good i` with the stated bound on endpoint loads. -/
theorem exists_designated_long {n : ℕ} (hn : 0 < n) (a : ℕ) (σ : ℕ → Equiv.Perm (Fin n))
    (hσ : ∀ i < a, ∀ x, σ i x ≠ x) (F good : ℕ → Finset (Fin n))
    (hF : ∀ i < a, OnDistinctCycles (σ i) (F i)) {q : ℕ} (hq : 0 < q)
    (hgood : ∀ i < a, ∀ v, (∃ x ∈ F i, (σ i).SameCycle v x) ∨
      q ≤ #{y ∈ good i | (σ i).SameCycle v y}) {lam : ℝ} (hlam : 0 < lam) :
    ∃ Ds : ℕ → Finset (Fin n), (∀ i < a, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x) ∧
      (∀ i < a, OnDistinctCycles (σ i) (Ds i)) ∧ (∀ i < a, ∀ x ∈ Ds i, x ∈ F i ∨ x ∈ good i) ∧
      ∀ v, ((∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) + if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ)
        : ℝ) ≤ ((∑ i ∈ range a, ((if v ∈ F i then 1 else 0) +
          if (σ i)⁻¹ v ∈ F i then 1 else 0) : ℕ) : ℝ) +
          (Real.log n + 2 * a * Real.exp lam / q) / lam := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : 0 ≤ Real.exp lam - 1 := by linarith [Real.one_le_exp hlam.le]
  -- the loads outside the sets `F i`
  have key : ∀ m ≤ a, ∃ N : ℕ → Finset (Fin n), (∀ i < m, OnDistinctCycles (σ i) (F i ∪ N i)) ∧
      (∀ i < m, ∀ v, ∃ x ∈ F i ∪ N i, (σ i).SameCycle v x) ∧ (∀ i < m, N i ⊆ good i) ∧
      ∑ v, Real.exp (lam * ((∑ i ∈ range m, ((if v ∈ N i then 1 else 0) +
        if (σ i)⁻¹ v ∈ N i then 1 else 0) : ℕ) : ℝ)) ≤
        n * (1 + 2 / q * (Real.exp lam - 1)) ^ m := by
    intro m
    induction m with
    | zero => intro _; exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨N, n1, n2, n3, n4⟩ := ih (by omega)
      set w : Fin n → ℝ := fun v => Real.exp (lam * ((∑ i ∈ range m, ((if v ∈ N i then 1 else 0) +
        if (σ i)⁻¹ v ∈ N i then 1 else 0) : ℕ) : ℝ)) with hw
      obtain ⟨N₁, m1, m2, m3, m4⟩ := exists_long_step (σ m) (F m) (good m) (hF m (by omega)) hq
        (hgood m (by omega)) w (fun v => (Real.exp_pos _).le) he
      let N' : ℕ → Finset (Fin n) := fun i => if i = m then N₁ else N i
      have e1 : ∀ i < m, N' i = N i := fun i hi => ite_eq_right (by omega)
      have e2 : N' m = N₁ := ite_eq_left rfl
      refine ⟨N', fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · rw [e1 i h]; exact n1 i h
        · rw [e2]; exact m1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · rw [e1 i h]; exact n2 i h
        · rw [e2]; exact m2
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
        · rw [e1 i h]; exact n3 i h
        · rw [e2]; exact m3
      · have h1 : ∀ v, Real.exp (lam * ((∑ i ∈ range (m + 1), ((if v ∈ N' i then 1 else 0) +
            if (σ i)⁻¹ v ∈ N' i then 1 else 0) : ℕ) : ℝ)) ≤
            w v * (1 + (Real.exp lam - 1) * ((if v ∈ N₁ then 1 else 0) +
              if (σ m)⁻¹ v ∈ N₁ then 1 else 0)) := by
          intro v
          have h2 : ∑ i ∈ range (m + 1), ((if v ∈ N' i then 1 else 0) +
              if (σ i)⁻¹ v ∈ N' i then 1 else 0) = ∑ i ∈ range m, ((if v ∈ N i then 1 else 0) +
              if (σ i)⁻¹ v ∈ N i then 1 else 0) + ((if v ∈ N₁ then 1 else 0) +
              if (σ m)⁻¹ v ∈ N₁ then 1 else 0) := by
            rw [sum_range_succ, e2]
            congr 1
            exact sum_congr rfl fun i hi => by rw [e1 i (mem_range.mp hi)]
          rw [h2, Nat.cast_add, mul_add, Real.exp_add]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          -- a vertex is an end of at most one chosen arc
          by_cases h3 : v ∈ N₁ <;> by_cases h4 : (σ m)⁻¹ v ∈ N₁
          · exfalso
            have h5 := m1 v (mem_union_right _ h3) _ (mem_union_right _ h4)
              (Equiv.Perm.SameCycle.symm (by
                have h6 := (Equiv.Perm.sameCycle_apply_right (f := σ m) (x := (σ m)⁻¹ v)
                  (y := (σ m)⁻¹ v)).mpr (Equiv.Perm.SameCycle.refl _ _)
                have h7 : σ m ((σ m)⁻¹ v) = v := (σ m).apply_symm_apply v
                rwa [h7] at h6))
            refine hσ m (by omega) v ?_
            conv_lhs => rw [h5]
            exact (σ m).apply_symm_apply v
          · rw [ite_eq_left h3, ite_eq_right h4, ite_eq_left h3, ite_eq_right h4]
            refine le_of_eq ?_; push_cast; ring_nf
          · rw [ite_eq_right h3, ite_eq_left h4, ite_eq_right h3, ite_eq_left h4]
            refine le_of_eq ?_; push_cast; ring_nf
          · rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h3, ite_eq_right h4]
            refine le_of_eq ?_; push_cast; simp
        refine (sum_le_sum fun v _ => h1 v).trans (m4.trans ?_)
        rw [pow_succ]
        calc (1 + 2 / q * (Real.exp lam - 1)) * ∑ v, w v ≤ (1 + 2 / q * (Real.exp lam - 1)) *
              (n * (1 + 2 / q * (Real.exp lam - 1)) ^ m) := by gcongr
          _ = _ := by ring
  obtain ⟨N, n1, n2, n3, n4⟩ := key a le_rfl
  refine ⟨fun i => F i ∪ N i, n2, n1, fun i hi x hx => (mem_union.mp hx).imp id fun h => n3 i hi h,
    fun v => ?_⟩
  set L : ℕ := ∑ i ∈ range a, ((if v ∈ N i then 1 else 0)
    + if (σ i)⁻¹ v ∈ N i then 1 else 0) with hL
  have h1 : Real.exp (lam * L) ≤ Real.exp (Real.log n + 2 * a * Real.exp lam / q) := by
    refine (single_le_sum (f := fun v => Real.exp (lam * ((∑ i ∈ range a,
      ((if v ∈ N i then 1 else 0) + if (σ i)⁻¹ v ∈ N i then 1 else 0) : ℕ) : ℝ)))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ v)).trans (n4.trans ?_)
    rw [Real.exp_add, Real.exp_log hn']
    gcongr
    calc (1 + 2 / q * (Real.exp lam - 1)) ^ a ≤ Real.exp (2 / q * Real.exp lam) ^ a := by
          gcongr
          have := Real.add_one_le_exp (2 / q * Real.exp lam)
          have h2 : 0 ≤ 2 / (q : ℝ) := by positivity
          nlinarith
      _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
  have h2 : (L : ℝ) ≤ (Real.log n + 2 * a * Real.exp lam / q) / lam := by
    rw [le_div_iff₀ hlam, mul_comm]
    exact Real.exp_le_exp.mp h1
  have h3 : ∑ i ∈ range a, ((if v ∈ F i ∪ N i then 1 else 0) +
      if (σ i)⁻¹ v ∈ F i ∪ N i then 1 else 0) ≤ ∑ i ∈ range a, ((if v ∈ F i then 1 else 0) +
      if (σ i)⁻¹ v ∈ F i then 1 else 0) + L := by
    rw [hL, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have h4 : ∀ x, (if x ∈ F i ∪ N i then 1 else 0) ≤ (if x ∈ F i then 1 else 0) +
        if x ∈ N i then 1 else 0 := fun x => by
      by_cases h5 : x ∈ F i <;> by_cases h6 : x ∈ N i <;> simp [h5, h6]
    have := h4 v
    have := h4 ((σ i)⁻¹ v)
    omega
  have h4 : ((∑ i ∈ range a, ((if v ∈ F i ∪ N i then 1 else 0) +
      if (σ i)⁻¹ v ∈ F i ∪ N i then 1 else 0) : ℕ) : ℝ) ≤ ((∑ i ∈ range a,
      ((if v ∈ F i then 1 else 0) + if (σ i)⁻¹ v ∈ F i then 1 else 0) : ℕ) : ℝ) + L := by
    exact_mod_cast h3
  linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
