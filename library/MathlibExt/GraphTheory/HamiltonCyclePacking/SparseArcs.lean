/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LongCycles
public import MathlibExt.GraphTheory.HamiltonCyclePacking.RegularMain

import MathlibExt.GraphTheory.HamiltonCyclePacking.EvenOrient
import Mathlib.Tactic

/-!
# Permutations and designated arcs in a sparse graph with few short cycles
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/- The degrees count every pair at most twice. -/
private theorem sum_pairsAt_le {n : ℕ} (E : Finset (Sym2 (Fin n))) (U : Finset (Fin n)) :
    ∑ v ∈ U, #(pairsAt E v) ≤ 2 * #E := by
  classical
  have h2 : ∑ v ∈ U, #(pairsAt E v) = ∑ e ∈ E, #{v ∈ U | v ∈ e} := by
    simp only [pairsAt, card_filter]; exact sum_comm
  rw [h2, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun e he => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
  refine (card_le_card (t := {x, y}) fun v hv => ?_).trans card_le_two
  rw [mem_insert, mem_singleton]
  exact Sym2.mem_iff.mp (mem_filter.mp hv).2

open Classical in
/- Two short cycles through one vertex. If small sets span at most as many pairs as vertices, a
vertex lies on a short cycle of at most one of the permutations. -/
private theorem short_cycles_unique {n L a : ℕ} {H : Finset (Sym2 (Fin n))}
    (hDU : ∀ U : Finset (Fin n), #U ≤ L → #{e ∈ H | ∀ v ∈ e, v ∈ U} ≤ #U)
    {σ : ℕ → Equiv.Perm (Fin n)} (hH : ∀ i < a, ∀ x, s(x, σ i x) ∈ H)
    (hσ2 : ∀ i < a, ∀ x, σ i (σ i x) ≠ x)
    (hσd : ∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j) {i j : ℕ} (hi : i < a)
    (hj : j < a) {v : Fin n}
    (hc : #{x | (σ i).SameCycle v x} + #{x | (σ j).SameCycle v x} ≤ L) : i = j := by
  by_contra hne
  have hinv : ∀ (i : ℕ) (x : Fin n), σ i ((σ i)⁻¹ x) = x := fun i x => (σ i).apply_symm_apply x
  set Ci : Finset (Fin n) := {x | (σ i).SameCycle v x} with hCi
  set Cj : Finset (Fin n) := {x | (σ j).SameCycle v x} with hCj
  set U := Ci ∪ Cj with hU
  set E : Finset (Sym2 (Fin n)) := {e ∈ H | ∀ v ∈ e, v ∈ U} with hE
  have hvi : v ∈ Ci := mem_filter.mpr ⟨mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
  have hvj : v ∈ Cj := mem_filter.mpr ⟨mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩
  -- the two arcs of a permutation at a vertex of its cycle
  have harcs : ∀ (l : ℕ), l < a → ∀ C : Finset (Fin n), C ⊆ U →
      (∀ x, x ∈ C ↔ (σ l).SameCycle v x) → ∀ w ∈ C,
      ({s(w, σ l w), s((σ l)⁻¹ w, w)} : Finset (Sym2 (Fin n))) ⊆ pairsAt E w ∧
        #({s(w, σ l w), s((σ l)⁻¹ w, w)} : Finset (Sym2 (Fin n))) = 2 := by
    intro l hl C hCU hC w hw
    have h1 : σ l w ∈ C := (hC _).mpr ((Equiv.Perm.sameCycle_apply_right).mpr ((hC w).mp hw))
    have h2 : (σ l)⁻¹ w ∈ C := by
      refine (hC _).mpr ((Equiv.Perm.sameCycle_apply_right (f := σ l)).mp ?_)
      rw [hinv]; exact (hC w).mp hw
    constructor
    · intro e he
      rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · refine mem_filter.mpr ⟨mem_filter.mpr ⟨hH l hl w, fun z hz => ?_⟩, Sym2.mem_mk_left _ _⟩
        rcases Sym2.mem_iff.mp hz with rfl | rfl
        · exact hCU hw
        · exact hCU h1
      · refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, fun z hz => ?_⟩, Sym2.mem_mk_right _ _⟩
        · have := hH l hl ((σ l)⁻¹ w)
          rwa [hinv] at this
        · rcases Sym2.mem_iff.mp hz with rfl | rfl
          · exact hCU h2
          · exact hCU hw
    · refine card_pair fun h => ?_
      rcases Sym2.eq_iff.mp h with ⟨h3, h4⟩ | ⟨-, h4⟩
      · exact hσ2 l hl w (by rw [h4]; exact h4)
      · refine hσ2 l hl ((σ l)⁻¹ w) ?_
        rw [hinv, h4]
  have hdeg : ∀ w ∈ U, 2 ≤ #(pairsAt E w) := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · obtain ⟨h1, h2⟩ := harcs i hi Ci subset_union_left (fun x => by simp [hCi]) w h
      rw [← h2]; exact card_le_card h1
    · obtain ⟨h1, h2⟩ := harcs j hj Cj subset_union_right (fun x => by simp [hCj]) w h
      rw [← h2]; exact card_le_card h1
  have hdegv : 4 ≤ #(pairsAt E v) := by
    obtain ⟨h1, h2⟩ := harcs i hi Ci subset_union_left (fun x => by simp [hCi]) v hvi
    obtain ⟨h3, h4⟩ := harcs j hj Cj subset_union_right (fun x => by simp [hCj]) v hvj
    have h5 : Disjoint ({s(v, σ i v), s((σ i)⁻¹ v, v)} : Finset (Sym2 (Fin n)))
        {s(v, σ j v), s((σ j)⁻¹ v, v)} := by
      rw [disjoint_left]
      intro e he he'
      have h6 : ∃ x, s(x, σ i x) = e := by
        rw [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · exact ⟨v, rfl⟩
        · exact ⟨(σ i)⁻¹ v, by rw [hinv]⟩
      have h7 : ∃ x, s(x, σ j x) = e := by
        rw [mem_insert, mem_singleton] at he'
        rcases he' with rfl | rfl
        · exact ⟨v, rfl⟩
        · exact ⟨(σ j)⁻¹ v, by rw [hinv]⟩
      obtain ⟨x, hx⟩ := h6
      obtain ⟨y, hy⟩ := h7
      exact hne (hσd i hi j hj x y (hx.trans hy.symm))
    have h6 := card_le_card (union_subset h1 h3)
    rw [card_union_of_disjoint h5, h2, h4] at h6
    exact h6
  have h1 := sum_pairsAt_le E U
  have h2 : 2 * #U + 2 ≤ ∑ w ∈ U, #(pairsAt E w) := by
    have hvU : v ∈ U := mem_union_left _ hvi
    rw [← add_sum_erase U _ hvU]
    have h3 : 2 * #(U.erase v) ≤ ∑ w ∈ U.erase v, #(pairsAt E w) := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun w hw => hdeg w (mem_of_mem_erase hw)
    have h4 := card_erase_add_one hvU
    omega
  have hc' : #Ci + #Cj ≤ L := hc
  have h3 : #E ≤ #U := le_trans (le_of_eq (by simp only [hE]))
    (hDU U ((card_union_le _ _).trans hc'))
  omega

open Classical in
/-- Under the sparse host, separation, cycle and load hypotheses, the family admits one arc per
cycle avoiding `X` with the stated load bound. -/
theorem exists_sparse_designated {n a q : ℕ} (hn : 0 < n) (hq : 0 < q) {H : Finset (Sym2 (Fin n))}
    {X : Finset (Fin n)} (hXX : ∀ x ∈ X, ∀ y ∈ X, s(x, y) ∉ H)
    (hX1 : ∀ v, #{x ∈ X | s(x, v) ∈ H} ≤ 1)
    (hDU : ∀ U : Finset (Fin n), #U ≤ 6 * q → #{e ∈ H | ∀ v ∈ e, v ∈ U} ≤ #U)
    {σ : ℕ → Equiv.Perm (Fin n)} (hH : ∀ i < a, ∀ x, s(x, σ i x) ∈ H)
    (hσ : ∀ i < a, ∀ x, σ i x ≠ x) (hσ2 : ∀ i < a, ∀ x, σ i (σ i x) ≠ x)
    (hσd : ∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j) {lam : ℝ} (hlam : 0 < lam) :
    ∃ Ds : ℕ → Finset (Fin n), (∀ i < a, ∀ v, ∃ x ∈ Ds i, (σ i).SameCycle v x) ∧
      (∀ i < a, OnDistinctCycles (σ i) (Ds i)) ∧ (∀ i < a, ∀ x ∈ Ds i, x ∉ X ∧ σ i x ∉ X) ∧
      ∀ v, ((∑ i ∈ range a, ((if v ∈ Ds i then 1 else 0) + if (σ i)⁻¹ v ∈ Ds i then 1 else 0) : ℕ)
        : ℝ) ≤ 1 + (Real.log n + 2 * a * Real.exp lam / q) / lam := by
  have hinv : ∀ (i : ℕ) (x : Fin n), σ i ((σ i)⁻¹ x) = x := fun i x => (σ i).apply_symm_apply x
  let good : ℕ → Finset (Fin n) := fun i => {x | x ∉ X ∧ σ i x ∉ X}
  -- a good arc near every vertex
  have hnear : ∀ i < a, ∀ v, v ∈ good i ∨ σ i v ∈ good i ∨ σ i (σ i v) ∈ good i := by
    intro i hi v
    have h1 : ∀ x ∈ X, σ i x ∈ good i := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _, fun h => hXX x hx _ h (hH i hi x), fun h => ?_⟩
      have h2 : ({x, σ i (σ i x)} : Finset (Fin n)) ⊆ {z ∈ X | s(z, σ i x) ∈ H} := by
        intro z hz
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨hx, hH i hi z⟩
        · have := hH i hi (σ i x)
          rw [Sym2.eq_swap] at this
          exact mem_filter.mpr ⟨h, this⟩
      have h3 := (card_le_card h2).trans (hX1 _)
      rw [card_pair (hσ2 i hi x).symm] at h3
      omega
    by_cases h2 : v ∈ X
    · exact .inr (.inl (h1 v h2))
    · by_cases h3 : σ i v ∈ X
      · exact .inr (.inr (h1 _ h3))
      · exact .inl (mem_filter.mpr ⟨mem_univ _, h2, h3⟩)
  have hS1 : ∀ i v, (σ i).SameCycle v (σ i v) := fun i v =>
    (Equiv.Perm.sameCycle_apply_right).mpr (Equiv.Perm.SameCycle.refl _ _)
  have hlen : ∀ i < a, ∀ v, #{x | (σ i).SameCycle v x} ≤
    3 * #{y ∈ good i | (σ i).SameCycle v y} := by
    intro i hi v
    let g : Fin n → Fin n := fun x => if x ∈ good i then x else if σ i x ∈ good i then σ i x
      else σ i (σ i x)
    refine card_le_mul_card_image_of_maps_to (f := g) (fun x hx => ?_) 3 fun y _ => ?_
    · have h1 := (mem_filter.mp hx).2
      simp only [g]
      split_ifs with h2 h3
      · exact mem_filter.mpr ⟨h2, h1⟩
      · exact mem_filter.mpr ⟨h3, h1.trans (hS1 i x)⟩
      · exact mem_filter.mpr ⟨((hnear i hi x).resolve_left h2).resolve_left h3,
          h1.trans ((hS1 i x).trans (hS1 i _))⟩
    · refine (card_le_card (t := {y, (σ i)⁻¹ y, (σ i)⁻¹ ((σ i)⁻¹ y)}) fun x hx => ?_).trans
        card_le_three
      have h1 := (mem_filter.mp hx).2
      have hi' : ∀ z, (σ i)⁻¹ (σ i z) = z := fun z => (σ i).symm_apply_apply z
      simp only [g] at h1
      rw [mem_insert, mem_insert, mem_singleton]
      split_ifs at h1 with h2 h3
      · exact .inl h1
      · exact .inr (.inl (by rw [← h1, hi']))
      · exact .inr (.inr (by rw [← h1, hi', hi']))
  -- one good arc in every cycle
  have hrep : ∀ i, ∃ R : Finset (Fin n), i < a → (∀ v, ∃ x ∈ R, (σ i).SameCycle v x) ∧
      OnDistinctCycles (σ i) R ∧ ∀ x ∈ R, x ∈ good i := by
    intro i
    by_cases hi : i < a
    · obtain ⟨R, h1, h2, h3⟩ := exists_cycle_representatives (σ i) (fun x => x ∈ good i) fun v => by
        rcases hnear i hi v with h | h | h
        · exact ⟨v, Equiv.Perm.SameCycle.refl _ _, h⟩
        · exact ⟨_, hS1 i v, h⟩
        · exact ⟨_, (hS1 i v).trans (hS1 i _), h⟩
      exact ⟨R, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose R hR using hrep
  let F : ℕ → Finset (Fin n) := fun i => {x ∈ R i | #{y ∈ good i | (σ i).SameCycle x y} < q}
  have hcong : ∀ i v x, (σ i).SameCycle v x →
      ({y ∈ good i | (σ i).SameCycle v y} : Finset (Fin n)) =
        {y ∈ good i | (σ i).SameCycle x y} := by
    intro i v x h
    ext y
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩
  obtain ⟨Ds, d1, d2, d3, d4⟩ := exists_designated_long hn a σ hσ F good
    (fun i hi x hx y hy => (hR i hi).2.1 x (mem_filter.mp hx).1 y (mem_filter.mp hy).1) hq
    (fun i hi v => by
      by_cases h : q ≤ #{y ∈ good i | (σ i).SameCycle v y}
      · exact .inr (h.trans (le_of_eq (by congr!)))
      · obtain ⟨x, h1, h2⟩ := (hR i hi).1 v
        refine .inl ⟨x, mem_filter.mpr ⟨h1, ?_⟩, h2⟩
        rw [← hcong i v x h2]
        exact not_le.mp h) hlam
  refine ⟨Ds, d1, d2, fun i hi x hx => ?_, fun v => (d4 v).trans ?_⟩
  · have h1 : x ∈ good i := by
      rcases d3 i hi x hx with h | h
      · exact (hR i hi).2.2 x (mem_filter.mp h).1
      · exact h
    exact (mem_filter.mp h1).2
  · -- at most one short cycle
    have hshort : ∀ i < a, (v ∈ F i ∨ (σ i)⁻¹ v ∈ F i) → #{x | (σ i).SameCycle v x} ≤ 3 * q := by
      intro i hi h
      have h1 : #{y ∈ good i | (σ i).SameCycle v y} < q := by
        rcases h with h | h
        · exact (mem_filter.mp h).2
        · have h2 : (σ i).SameCycle v ((σ i)⁻¹ v) := by
            have := hS1 i ((σ i)⁻¹ v)
            rw [hinv] at this
            exact this.symm
          rw [hcong i v _ h2]
          exact (mem_filter.mp h).2
      have h2 := hlen i hi v
      omega
    have hF : ∑ i ∈ range a, ((if v ∈ F i then 1 else 0) + if (σ i)⁻¹ v ∈ F i then 1 else 0) ≤
        #{i ∈ range a | v ∈ F i ∨ (σ i)⁻¹ v ∈ F i} := by
      rw [card_filter]
      refine sum_le_sum fun i hi => ?_
      have hi' := mem_range.mp hi
      by_cases h1 : v ∈ F i <;> by_cases h2 : (σ i)⁻¹ v ∈ F i
      · exfalso
        have h3 := hS1 i ((σ i)⁻¹ v)
        rw [hinv] at h3
        have h4 := (hR i hi').2.1 _ (mem_filter.mp h2).1 _ (mem_filter.mp h1).1 h3
        refine hσ i hi' v ?_
        conv_lhs => rw [← h4]
        exact hinv i v
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left (.inl h1)]
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (.inr h2)]
      · rw [ite_eq_right h1, ite_eq_right h2]; exact Nat.zero_le _
    have hone : #{i ∈ range a | v ∈ F i ∨ (σ i)⁻¹ v ∈ F i} ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨h1, h2⟩ := mem_filter.mp hi
      obtain ⟨h3, h4⟩ := mem_filter.mp hj
      have h5 := hshort i (mem_range.mp h1) h2
      have h6 := hshort j (mem_range.mp h3) h4
      refine short_cycles_unique hDU hH hσ2 hσd (mem_range.mp h1) (mem_range.mp h3) (v := v)
        ((Nat.add_le_add (le_trans (le_of_eq ?_) h5) (le_trans (le_of_eq ?_) h6)).trans
          (by omega)) <;>
        congr!
    have h1 : ((∑ i ∈ range a, ((if v ∈ F i then 1 else 0) +
        if (σ i)⁻¹ v ∈ F i then 1 else 0) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hF.trans hone
    linarith

/-- A regular oriented subrelation supported on `H` gives permutations with pairs in `H`, no fixed
points or two-cycles and the stated disjointness and cycle bounds. -/
theorem exists_oriented_permutations {n a : ℕ} {H : Finset (Sym2 (Fin n))}
    {B : Fin n → Fin n → Prop} (hB : Orients B H) (hH : ∀ e ∈ H, ¬ e.IsDiag)
    {S : Fin n → Finset (Fin n)} (s0 : ∀ x, ∀ y ∈ S x, B x y) (s1 : ∀ x, #(S x) = a)
    (s2 : ∀ y, #{x | y ∈ S x} = a) :
    ∃ σ : ℕ → Equiv.Perm (Fin n), (∀ i < a, ∀ x, s(x, σ i x) ∈ H) ∧ (∀ i < a, ∀ x, σ i x ≠ x) ∧
      (∀ i < a, ∀ x, σ i (σ i x) ≠ x) ∧
      (∀ i < a, ∀ j < a, ∀ x y, s(x, σ i x) = s(y, σ j y) → i = j) ∧
      ∀ Ds : ℕ → Finset (Fin n), (∀ i < a, OnDistinctCycles (σ i) (Ds i)) →
        ((∑ i ∈ range a, #(Ds i) : ℕ) : ℝ) ≤ 16 * n * √a + a := by
  obtain ⟨σ, t1, t2, t3⟩ := exists_perm_family a S s1 s2
  have hσW : ∀ i < a, ∀ x, s(x, σ i x) ∈ H := fun i hi x => hB.mem x _ (s0 x _ (t1 i hi x))
  refine ⟨σ, hσW, fun i hi x h => hH _ (hσW i hi x) (by simp [h]), fun i hi x h => ?_,
    fun i hi j hj x y h => ?_, fun Ds hDs => ?_⟩
  · have h1 := s0 _ _ (t1 i hi (σ i x))
    rw [h] at h1
    exact hB.anti _ _ h1 (s0 _ _ (t1 i hi x))
  · rcases Sym2.eq_iff.mp h with ⟨rfl, h2⟩ | ⟨h1, h2⟩
    · exact t2 i hi j hj x h2
    · have h3 := s0 _ _ (t1 i hi x)
      have h4 := s0 _ _ (t1 j hj y)
      rw [← h1] at h4
      rw [h2] at h3
      exact absurd h4 (hB.anti _ _ h3)
  · push_cast
    calc ∑ i ∈ range a, (#(Ds i) : ℝ) ≤ ∑ i ∈ range a, (8 * n * (1 / √((i : ℝ) + 1)) + 1) := by
          refine sum_le_sum fun i hi => ?_
          have := t3 i (mem_range.mp hi) (Ds i) (hDs i (mem_range.mp hi))
          rw [mul_one_div]; exact this
      _ = 8 * n * ∑ i ∈ range a, 1 / √((i : ℝ) + 1) + a := by
          rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
      _ ≤ 8 * n * (2 * √a) + a := by gcongr; exact sum_inv_sqrt_le a
      _ = _ := by ring

end MathlibExt.GraphTheory.HamiltonCyclePacking
