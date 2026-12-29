/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Decompose

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic

/-!
# Packing Hamilton cycles in a graph with a sparse well-labelled complement
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset SimpleGraph

private theorem exists_two_mul_eq_sum_dg {V : Type*} [Fintype V] (L : SimpleGraph V) :
    ∃ k : ℤ, ∑ x, dg L x = 2 * k := by
  classical
  refine ⟨#L.edgeFinset, ?_⟩
  have h := L.sum_degrees_eq_twice_card_edges
  have h2 : ∑ x, dg L x = ((∑ x, L.degree x : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold dg
    rw [← card_neighborFinset_eq_degree]
    congr 2
    ext y; simp
  rw [h2, h]; push_cast; ring

open Classical in
/-- Suppose `h > 0`, `n = 2h + d + 1 + 2t` and `G` contains the complement of a graph supported
below `2h` of maximum degree at most `d`. Under the deficiency and sum-class bounds and the load
bounds for `t` distinct differences in `[1, 2h]`, `G` has a packing of size `h + t`. -/
theorem hasHamPacking_of_labelled_leave {n h t d : ℕ} (hh : 0 < h) (F G : SimpleGraph (Fin n))
    (hG : ∀ x y, x ≠ y → ¬ F.Adj x y → G.Adj x y) (hF : ∀ x y, F.Adj x y → x.val < 2 * h)
    (hn : n = 2 * h + (d + 1 + 2 * t)) (hdeg : ∀ x, dg F x ≤ d)
    (hdef : ∑ x with x.val < 2 * h, ((d : ℤ) - dg F x) ≤ d * (d + 1 + 2 * t))
    (dl : Fin t → ℕ) (hinj : Function.Injective dl) (hdl : ∀ i, 1 ≤ dl i ∧ dl i ≤ 2 * h)
    (I : ℕ → Finset (Fin t))
    (H1 : ∀ j < h, #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ cls h a.1 a.2 = j} + 4 * (t - #(I j)) ≤
      2 * (d + 2 * t))
    (H2 : ∀ i, 2 * dl i + #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ ds a.1 a.2 = dl i} +
      4 * #{j ∈ range h | i ∈ I j} ≤ 2 * (d + 1 + 2 * t)) :
    HasHamPacking G (h + t) := by
  classical
  have hF2 : ∀ x y, F.Adj x y → y.val < 2 * h := fun x y hxy => hF y x hxy.symm
  let κ := kap h dl I
  have hκ : ∀ x y, κ x y = κ y x := kap_comm h dl I
  let L : Fin (h + t) → SimpleGraph (Fin n) := fun c => piece h F κ hκ c
  let M : Finset (Fin n) := {x | x.val < 2 * h}
  have hMmem (x : Fin n) : x ∈ M ↔ x.val < 2 * h := by simp [M]
  have hMcard : #M = 2 * h := by
    have : M = (univ : Finset (Fin (2 * h))).map (Fin.castLEEmb (by omega)) := by
      ext x
      simp only [hMmem, mem_map, mem_univ, true_and]
      constructor
      · intro hx; exact ⟨⟨x, hx⟩, Fin.ext rfl⟩
      · rintro ⟨y, rfl⟩; exact y.isLt
    rw [this, card_map, card_univ, Fintype.card_fin]
  have hgcast : (n : ℤ) - #M = d + 1 + 2 * t := by rw [hMcard, hn]; push_cast; ring
  have hLout (c) (x : Fin n) (hx : x ∉ M) : dg (L c) x = 0 := by
    unfold dg
    rw [filter_false_of_mem]; · simp
    intro y _ hxy
    exact hx ((hMmem x).mpr hxy.2.1)
  -- membership in the pieces
  have hLadj (c) (x y : Fin n) : (L c).Adj x y ↔
      x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ ¬ F.Adj x y ∧ κ x y = c := Iff.rfl
  -- sums over all colours
  have hcol (x : Fin n) (hx : x ∈ M) : ∑ c, dg (L c) x = 2 * h - 1 - dg F x := by
    have h1 : #((M.erase x).filter fun y => ¬ F.Adj x y) = ∑ c : Fin (h + t),
        #{y | (L c).Adj x y} := by
      rw [card_eq_sum_card_fiberwise (f := fun y : Fin n => κ x y) (t := range (h + t))
        (fun y _ => by simpa using kap_lt hh dl I x y), ← Fin.sum_univ_eq_sum_range
        (fun c => #(((M.erase x).filter fun y => ¬ F.Adj x y).filter fun y : Fin n => κ x y = c))]
      refine sum_congr rfl fun c _ => congrArg card ?_
      ext y
      simp only [mem_filter, mem_erase, mem_univ, true_and, hLadj, hMmem]
      have hx' := (hMmem x).mp hx
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1.symm, hx', h2, h3, h4⟩
      · rintro ⟨h1, -, h2, h3, h4⟩; exact ⟨⟨⟨h1.symm, h2⟩, h3⟩, h4⟩
    have h2 : #((M.erase x).filter fun y => F.Adj x y) = #{y | F.Adj x y} := by
      congr 1
      ext y
      simp only [mem_filter, mem_erase, mem_univ, true_and, hMmem]
      exact ⟨fun h' => h'.2, fun h' => ⟨⟨h'.ne.symm, hF2 x y h'⟩, h'⟩⟩
    have h3 := card_filter_add_card_filter_not (s := M.erase x) (fun y => F.Adj x y)
    rw [card_erase_of_mem hx, hMcard, h1, h2] at h3
    unfold dg
    rw [← Nat.cast_sum]
    omega
  have hsumM (c) : ∑ x ∈ M, dg (L c) x = ∑ x, dg (L c) x :=
    sum_subset (subset_univ _) fun x _ hx => hLout c x hx
  choose e he using fun c => exists_two_mul_eq_sum_dg (L c)
  have hp (c) : ∑ x ∈ M, (2 - dg (L c) x) = 2 * (2 * h - e c) := by
    rw [sum_sub_distrib, hsumM, he, sum_const, hMcard]
    simp only [nsmul_eq_mul]; push_cast; ring
  -- lower bounds on the sizes
  have hsize (c) : ∑ x ∈ M, (2 - dg (L c) x) ≤ 2 * (d + 1 + 2 * t) := by
    rcases Nat.lt_or_ge c.val h with hc | hc
    · -- sum classes
      set j := c.val with hj
      have hpt : ∀ x ∈ M, (2 : ℤ) ≤ dg (L c) x + (if x.val = j ∨ x.val = j + h then 1 else 0) +
          #{y : Fin n | F.Adj x y ∧ cls h x y = j} +
          #{y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ cls h x y = j) ∧
            ∃ i, dl i = ds x y ∧ i ∉ I j} := by
        intro x hx
        have hx' := (hMmem x).mp hx
        let y₁ : Fin n := ⟨if x.val ≤ 2 * j then 2 * j - x.val else 2 * j + 2 * h - x.val, by
          split_ifs <;> omega⟩
        let y₂ : Fin n := ⟨if x.val ≤ 2 * j + 1 then 2 * j + 1 - x.val else
          2 * j + 1 + 2 * h - x.val, by split_ifs <;> omega⟩
        have hy₁ : y₁.val < 2 * h ∧ cls h x y₁ = j := by
          have h1 : y₁.val < 2 * h := by simp only [y₁]; split_ifs <;> omega
          refine ⟨h1, (cls_eq_iff hx' h1 hc).mpr ?_⟩
          simp only [y₁]; split_ifs <;> omega
        have hy₂ : y₂.val < 2 * h ∧ cls h x y₂ = j := by
          have h1 : y₂.val < 2 * h := by simp only [y₂]; split_ifs <;> omega
          refine ⟨h1, (cls_eq_iff hx' h1 hc).mpr ?_⟩
          simp only [y₂]; split_ifs <;> omega
        have hne : y₁ ≠ y₂ := by
          intro h'
          have h2 := congrArg Fin.val h'
          simp only [y₁, y₂] at h2
          split_ifs at h2 <;> omega
        have hsub : ({y₁, y₂} : Finset (Fin n)) ⊆
            ((({y | (L c).Adj x y} : Finset (Fin n)) ∪
              (if x.val = j ∨ x.val = j + h then {x} else ∅)) ∪
              ({y : Fin n | F.Adj x y ∧ cls h x y = j} : Finset (Fin n))) ∪
              ({y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ cls h x y = j) ∧
                ∃ i, dl i = ds x y ∧ i ∉ I j} : Finset (Fin n)) := by
          have key : ∀ y : Fin n, y.val < 2 * h → cls h x y = j → x ≠ y → y ∈
              ((({y | (L c).Adj x y} : Finset (Fin n)) ∪
              (if x.val = j ∨ x.val = j + h then {x} else ∅)) ∪
              ({y : Fin n | F.Adj x y ∧ cls h x y = j} : Finset (Fin n))) ∪
              ({y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ cls h x y = j) ∧
                ∃ i, dl i = ds x y ∧ i ∉ I j} : Finset (Fin n)) := by
            intro y hy hcy hxy
            by_cases h1 : F.Adj x y
            · exact mem_union_left _ (mem_union_right _ (by simp [h1, hcy]))
            by_cases h2 : ∃ i, dl i = ds x y ∧ i ∉ I j
            · exact mem_union_right _ (by simp [hxy, hx', hy, hcy, h2])
            · refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
              simp only [mem_filter, mem_univ, true_and, hLadj]
              refine ⟨hxy, hx', hy, h1, ?_⟩
              simp only [κ]
              rw [kap_of_not (by rw [hcy]; exact h2), hcy]
          intro y hy
          rw [mem_insert, mem_singleton] at hy
          rcases hy with rfl | rfl
          · by_cases h1 : x = y₁
            · refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
              have h2 := congrArg Fin.val h1
              have h3 : x.val = j ∨ x.val = j + h := by
                simp only [y₁] at h2; split_ifs at h2 <;> omega
              rw [ite_eq_left h3, ← h1]
              exact mem_singleton_self _
            · exact key _ hy₁.1 hy₁.2 h1
          · refine key _ hy₂.1 hy₂.2 fun h1 => ?_
            have h2 := congrArg Fin.val h1
            simp only [y₂] at h2; split_ifs at h2 <;> omega
        have h3 := card_le_card hsub
        rw [card_pair hne] at h3
        have h4 := h3.trans ((card_union_le _ _).trans (Nat.add_le_add_right
          ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)) _))
        have h5 : #(if x.val = j ∨ x.val = j + h then ({x} : Finset (Fin n)) else ∅) =
            if x.val = j ∨ x.val = j + h then 1 else 0 := by split_ifs <;> simp
        rw [h5] at h4
        unfold dg
        exact_mod_cast h4
      have hs1 : ∑ x ∈ M, (if x.val = j ∨ x.val = j + h then 1 else 0 : ℤ) ≤ 2 := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have : ({x ∈ M | x.val = j ∨ x.val = j + h} : Finset (Fin n)) ⊆
            {⟨j, by omega⟩, ⟨j + h, by omega⟩} := by
          intro x hx
          rw [mem_filter] at hx
          rw [mem_insert, mem_singleton]
          rcases hx.2 with h1 | h1
          · exact .inl (Fin.ext h1)
          · exact .inr (Fin.ext h1)
        exact_mod_cast (card_le_card this).trans card_le_two
      have hs2 : ∑ x ∈ M, (#{y : Fin n | F.Adj x y ∧ cls h x y = j} : ℤ) ≤
          #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ cls h a.1 a.2 = j} := by
        have h1 : #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ cls h a.1 a.2 = j} =
            ∑ x, #{y : Fin n | F.Adj x y ∧ cls h x y = j} := by
          rw [card_filter, Fintype.sum_prod_type]
          simp only [card_filter]
        rw [h1]
        push_cast
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      have hs3 : ∑ x ∈ M, (#{y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧
          cls h x y = j) ∧ ∃ i, dl i = ds x y ∧ i ∉ I j} : ℤ) ≤ 4 * (t - #(I j) : ℕ) := by
        have h1 : ∀ x : Fin n, #{y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧
            cls h x y = j) ∧ ∃ i, dl i = ds x y ∧ i ∉ I j} ≤ ∑ i ∈ (I j)ᶜ,
            #{y : Fin n | x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ cls h x y = j ∧
              ds x y = dl i} := by
          intro x
          refine (card_le_card ?_).trans card_biUnion_le
          intro y hy
          simp only [mem_filter, mem_univ, true_and] at hy
          obtain ⟨⟨a1, a2, a3, a4⟩, i, a5, a6⟩ := hy
          simp only [mem_biUnion, mem_compl, mem_filter, mem_univ, true_and]
          exact ⟨i, a6, a1, a2, a3, a4, a5.symm⟩
        have h2 : ∑ x ∈ M, #{y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧
            cls h x y = j) ∧ ∃ i, dl i = ds x y ∧ i ∉ I j} ≤ ∑ i ∈ (I j)ᶜ, 4 := by
          calc _ ≤ ∑ x, ∑ i ∈ (I j)ᶜ, #{y : Fin n | x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧
                cls h x y = j ∧ ds x y = dl i} :=
                (sum_le_sum_of_subset (subset_univ _)).trans (sum_le_sum fun x _ => h1 x)
            _ = ∑ i ∈ (I j)ᶜ, ∑ x, #{y : Fin n | x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧
                cls h x y = j ∧ ds x y = dl i} := sum_comm
            _ ≤ _ := by
                refine sum_le_sum fun i _ => ?_
                have h3 := card_cls_ds_le (n := n) (δ := dl i) hc
                rw [card_filter, Fintype.sum_prod_type] at h3
                simpa only [card_filter] using h3
        rw [sum_const, card_compl, Fintype.card_fin, smul_eq_mul, mul_comm _ 4] at h2
        exact_mod_cast h2
      have h4 := sum_le_sum hpt
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at h4
      have h5 : ((#{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ cls h a.1 a.2 = j} +
          4 * (t - #(I j)) : ℕ) : ℤ) ≤ (2 * (d + 2 * t) : ℕ) := by exact_mod_cast H1 j hc
      push_cast at h5 hs3
      rw [sum_sub_distrib]
      linarith
    · -- difference classes
      obtain ⟨i, hi⟩ : ∃ i : Fin t, c.val = h + i := ⟨⟨c.val - h, by omega⟩, by simp; omega⟩
      have hpt : ∀ x ∈ M, (2 : ℤ) ≤ dg (L c) x + (if 2 * h ≤ x.val + dl i then 1 else 0) +
          (if x.val < dl i then 1 else 0) +
          #{y : Fin n | F.Adj x y ∧ ds x y = dl i} +
          #{y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ ds x y = dl i) ∧
            i ∈ I (cls h x y)} := by
        intro x hx
        have hx' := (hMmem x).mp hx
        have key : ∀ y : Fin n, y.val < 2 * h → ds x y = dl i → x ≠ y → y ∈
            (({y | (L c).Adj x y} : Finset (Fin n)) ∪
              ({y : Fin n | F.Adj x y ∧ ds x y = dl i} : Finset (Fin n))) ∪
              ({y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ ds x y = dl i) ∧
                i ∈ I (cls h x y)} : Finset (Fin n)) := by
          intro y hy hdy hxy
          by_cases h1 : F.Adj x y
          · exact mem_union_left _ (mem_union_right _ (by simp [h1, hdy]))
          by_cases h2 : i ∈ I (cls h x y)
          · exact mem_union_right _ (by simp [hxy, hx', hy, hdy, h2])
          · refine mem_union_left _ (mem_union_left _ ?_)
            simp only [mem_filter, mem_univ, true_and, hLadj]
            refine ⟨hxy, hx', hy, h1, ?_⟩
            simp only [κ]
            rw [kap_of_mem hinj hdy.symm h2, hi]
        have hcount : ∀ s : Finset (Fin n), (∀ y ∈ s, y.val < 2 * h ∧ ds x y = dl i ∧ x ≠ y) →
            (#s : ℤ) ≤ dg (L c) x + #{y : Fin n | F.Adj x y ∧ ds x y = dl i} +
              #{y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ ds x y = dl i) ∧
                i ∈ I (cls h x y)} := by
          intro s hs
          have h3 := (card_le_card fun y hy => key y (hs y hy).1 (hs y hy).2.1 (hs y hy).2.2).trans
            ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
          unfold dg
          exact_mod_cast h3
        have hd1 := (hdl i).1
        by_cases c1 : 2 * h ≤ x.val + dl i
        · by_cases c2 : x.val < dl i
          · have := hcount ∅ (by simp)
            simp only [card_empty] at this
            rw [ite_eq_left c1, ite_eq_left c2]
            push_cast at this
            linarith
          · have := hcount {⟨x.val - dl i, by omega⟩} (by
              intro y hy
              rw [mem_singleton] at hy
              subst hy
              refine ⟨by dsimp only; omega, by unfold ds; dsimp only; omega, fun h' => ?_⟩
              have := congrArg Fin.val h'
              dsimp only at this; omega)
            rw [card_singleton] at this
            rw [ite_eq_left c1, ite_eq_right c2]
            push_cast at this
            linarith
        · by_cases c2 : x.val < dl i
          · have := hcount {⟨x.val + dl i, by omega⟩} (by
              intro y hy
              rw [mem_singleton] at hy
              subst hy
              refine ⟨by dsimp only; omega, by unfold ds; dsimp only; omega, fun h' => ?_⟩
              have := congrArg Fin.val h'
              dsimp only at this; omega)
            rw [card_singleton] at this
            rw [ite_eq_right c1, ite_eq_left c2]
            push_cast at this
            linarith
          · have hne : (⟨x.val + dl i, by omega⟩ : Fin n) ≠ ⟨x.val - dl i, by omega⟩ := by
              intro h'
              have := congrArg Fin.val h'
              dsimp only at this; omega
            have := hcount {⟨x.val + dl i, by omega⟩, ⟨x.val - dl i, by omega⟩} (by
              intro y hy
              rw [mem_insert, mem_singleton] at hy
              rcases hy with rfl | rfl
              · refine ⟨by dsimp only; omega, by unfold ds; dsimp only; omega, fun h' => ?_⟩
                have := congrArg Fin.val h'
                dsimp only at this; omega
              · refine ⟨by dsimp only; omega, by unfold ds; dsimp only; omega, fun h' => ?_⟩
                have := congrArg Fin.val h'
                dsimp only at this; omega)
            rw [card_pair hne] at this
            rw [ite_eq_right c1, ite_eq_right c2]
            push_cast at this
            linarith
      have hval (P : ℕ → Prop) [DecidablePred P] (k : ℕ) (hk : ∀ a < 2 * h, P a → a ∈
          (if k = 0 then range (dl i) else Ico (2 * h - dl i) (2 * h))) :
          ∑ x ∈ M, (if P x.val then 1 else 0 : ℤ) ≤ dl i := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have h1 : #({x ∈ M | P x.val} : Finset (Fin n)) ≤
            #(if k = 0 then range (dl i) else Ico (2 * h - dl i) (2 * h)) := by
          refine card_le_card_of_injOn (fun x => x.val) ?_ fun a _ b _ h' => Fin.ext h'
          intro x hx
          rw [mem_coe, mem_filter] at hx
          exact mem_coe.mpr (hk x.val ((hMmem x).mp hx.1) hx.2)
        have h2 : #(if k = 0 then range (dl i) else Ico (2 * h - dl i) (2 * h)) ≤ dl i := by
          split_ifs
          · simp
          · rw [Nat.card_Ico]; omega
        exact_mod_cast h1.trans h2
      have hs1 := hval (fun a => 2 * h ≤ a + dl i) 1 (by
        intro a ha h'; simp only [one_ne_zero, ite_false, mem_Ico]; omega)
      have hs1' := hval (fun a => a < dl i) 0 (by
        intro a ha h'; simpa using h')
      have hs2 : ∑ x ∈ M, (#{y : Fin n | F.Adj x y ∧ ds x y = dl i} : ℤ) ≤
          #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ ds a.1 a.2 = dl i} := by
        have h1 : #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ ds a.1 a.2 = dl i} =
            ∑ x, #{y : Fin n | F.Adj x y ∧ ds x y = dl i} := by
          rw [card_filter, Fintype.sum_prod_type]
          simp only [card_filter]
        rw [h1]
        push_cast
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
      have hs3 : ∑ x ∈ M, (#{y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧
          ds x y = dl i) ∧ i ∈ I (cls h x y)} : ℤ) ≤ 4 * #{j ∈ range h | i ∈ I j} := by
        have h1 : ∀ x : Fin n, #{y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧
            ds x y = dl i) ∧ i ∈ I (cls h x y)} ≤ ∑ j ∈ range h with i ∈ I j,
            #{y : Fin n | x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧ cls h x y = j ∧
              ds x y = dl i} := by
          intro x
          refine (card_le_card ?_).trans card_biUnion_le
          intro y hy
          simp only [mem_filter, mem_univ, true_and] at hy
          obtain ⟨⟨a1, a2, a3, a4⟩, a5⟩ := hy
          simp only [mem_biUnion, mem_filter, mem_univ, true_and, mem_range]
          exact ⟨cls h x y, ⟨cls_lt hh, a5⟩, a1, a2, a3, rfl, a4⟩
        have h2 : ∑ x ∈ M, #{y : Fin n | (x ≠ y ∧ x.val < 2 * h ∧ y.val < 2 * h ∧
            ds x y = dl i) ∧ i ∈ I (cls h x y)} ≤ ∑ j ∈ range h with i ∈ I j, 4 := by
          calc _ ≤ ∑ x, ∑ j ∈ range h with i ∈ I j, #{y : Fin n | x ≠ y ∧ x.val < 2 * h ∧
                y.val < 2 * h ∧ cls h x y = j ∧ ds x y = dl i} :=
                (sum_le_sum_of_subset (subset_univ _)).trans (sum_le_sum fun x _ => h1 x)
            _ = ∑ j ∈ range h with i ∈ I j, ∑ x, #{y : Fin n | x ≠ y ∧ x.val < 2 * h ∧
                y.val < 2 * h ∧ cls h x y = j ∧ ds x y = dl i} := sum_comm
            _ ≤ _ := by
                refine sum_le_sum fun j hj => ?_
                have hj' := mem_range.mp (mem_filter.mp hj).1
                have h3 := card_cls_ds_le (n := n) (δ := dl i) hj'
                rw [card_filter, Fintype.sum_prod_type] at h3
                simpa only [card_filter] using h3
        rw [sum_const, smul_eq_mul, mul_comm _ 4] at h2
        exact_mod_cast h2
      have h4 := sum_le_sum hpt
      rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib] at h4
      have h5 : ((2 * dl i + #{a : Fin n × Fin n | F.Adj a.1 a.2 ∧ ds a.1 a.2 = dl i} +
          4 * #{j ∈ range h | i ∈ I j} : ℕ) : ℤ) ≤ (2 * (d + 1 + 2 * t) : ℕ) := by
        exact_mod_cast H2 i
      push_cast at h5 hs3
      rw [sum_sub_distrib]
      linarith
  have hacyc (c) : (L c).IsAcyclic := by
    rcases Nat.lt_or_ge c.val h with hc | hc
    · exact isAcyclic_sumClass hc fun x y hxy =>
        ⟨hxy.2.1, hxy.2.2.1, kap_eq_of_lt hc hxy.2.2.2.2⟩
    · obtain ⟨i, hi⟩ : ∃ i : Fin t, c.val = h + i := ⟨⟨c.val - h, by omega⟩, by simp; omega⟩
      exact isAcyclic_difference (δ := dl i) fun x y hxy =>
        kap_eq_add hh (hxy.2.2.2.2.trans hi)
  have state : PathState G (h + t) M (n - #M) L (fun c => 2 * h - e c) := by
    rw [hgcast]
    refine ⟨fun c x y hxy => hG x y hxy.1 hxy.2.2.2.1, fun c x y hxy => (hMmem x).mpr hxy.2.1,
      fun c c' x y h1 h2 => Fin.ext (h1.2.2.2.2.symm.trans h2.2.2.2.2), ?_, ?_, ?_, hp, ?_, ?_⟩
    · -- degrees
      intro c x
      have h2 : #(univ : Finset Bool) = 2 := rfl
      unfold dg
      have h3 : #({y | (L c).Adj x y} : Finset (Fin n)) ≤ 2 := by
        rw [← h2]
        rcases Nat.lt_or_ge c.val h with hc | hc
        · refine card_le_card_of_injOn (fun y => decide ((x.val + y.val) % 2 = 0))
            (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
          intro y hy z hz hyz
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hz
          have a1 := (cls_eq_iff hy.2.1 hy.2.2.1 hc).mp (kap_eq_of_lt hc hy.2.2.2.2)
          have a2 := (cls_eq_iff hz.2.1 hz.2.2.1 hc).mp (kap_eq_of_lt hc hz.2.2.2.2)
          have a3 := hy.2.2.1
          have a4 := hz.2.2.1
          simp only [decide_eq_decide] at hyz
          exact Fin.ext (by omega)
        · obtain ⟨i, hi⟩ : ∃ i : Fin t, c.val = h + i :=
            ⟨⟨c.val - h, by omega⟩, by simp; omega⟩
          refine card_le_card_of_injOn (fun y => decide (x.val < y.val))
            (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
          intro y hy z hz hyz
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy hz
          have a1 := kap_eq_add hh (hy.2.2.2.2.trans hi)
          have a2 := kap_eq_add hh (hz.2.2.2.2.trans hi)
          unfold ds at a1 a2
          simp only [decide_eq_decide] at hyz
          exact Fin.ext (by omega)
      exact_mod_cast h3
    · -- components
      intro c x hx
      refine (sum_congr ?_ fun _ _ => rfl).trans (sum_component_of_isAcyclic (hacyc c) x)
      ext y
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h' => h'.2, fun h' => ⟨?_, h'⟩⟩
      by_contra hy
      have hiso : ∀ z, ¬ (L c).Adj y z := fun z hz => hy ((hMmem y).mpr hz.2.1)
      have := eq_of_reachable_isolated hiso h'.symm
      exact hy (this ▸ hx)
    · -- vertices
      intro x hx
      rw [sum_sub_distrib, hcol x hx]
      have := hdeg x
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      linarith
    · intro c
      have := hsize c
      rw [hp] at this
      linarith
    · -- total
      have h1 : ∑ c, (2 * e c) = ∑ x ∈ M, (2 * h - 1 - dg F x) := by
        rw [← sum_congr rfl fun x hx => hcol x hx, sum_comm]
        exact sum_congr rfl fun c _ => by rw [hsumM, he]
      have h2 : ∑ x ∈ M, ((d : ℤ) - dg F x) ≤ d * (d + 1 + 2 * t) := hdef
      rw [sum_sub_distrib, sum_const, hMcard] at h1 h2
      simp only [nsmul_eq_mul] at h1 h2
      have h3 : ∑ c, ((d : ℤ) + 1 + 2 * t - (2 * h - e c)) =
          (h + t) * (d + 1 + 2 * t - 2 * h) + ∑ c, e c := by
        have : ∀ c, (d : ℤ) + 1 + 2 * t - (2 * h - e c) = (d + 1 + 2 * t - 2 * h) + e c :=
          fun c => by ring
        simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      rw [h3, mul_add, mul_sum, h1]
      push_cast at h2 ⊢
      nlinarith
  refine state.hasHamPacking (by rw [hMcard]; omega) fun u hu x hxu => hG x u hxu fun h' => ?_
  exact hu ((hMmem u).mpr (hF2 x u h'))

end MathlibExt.GraphTheory.HamiltonCyclePacking
