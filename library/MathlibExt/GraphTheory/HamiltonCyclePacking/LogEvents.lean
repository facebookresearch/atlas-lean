/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.BalancedSubset
public import MathlibExt.GraphTheory.HamiltonCyclePacking.LogMoments

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.LogQuantile
import MathlibExt.GraphTheory.HamiltonCyclePacking.SparseUpper
import Mathlib.Tactic

/-!
# The structure of a random graph of logarithmic degree
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

open Classical in
/-- The vertices of degree at most `t`. -/
noncomputable def lowSet {n : ℕ} (S : Finset (Sym2 (Fin n))) (t : ℕ) : Finset (Fin n) :=
  {v | #{u | s(v, u) ∈ S} ≤ t}

open Classical in
/-- A vertex belongs to `lowSet S t` exactly when its degree in `S` is at most `t`. -/
theorem mem_lowSet {n t : ℕ} {S : Finset (Sym2 (Fin n))} {v : Fin n} :
    v ∈ lowSet S t ↔ #{u | s(v, u) ∈ S} ≤ t := by simp [lowSet]

/-- For `0 ≤ ρ ≤ 1`, if each event indexed by `I` has probability at most `b`, their union has
probability at most `#I * b`. -/
theorem pr_exists_card_le {α ι : Type*} {E : Finset α} {ρ b : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1)
    (I : Finset ι) (P : ι → Finset α → Prop) (hb : ∀ i ∈ I, pr E ρ (P i) ≤ b) :
    pr E ρ (fun S => ∃ i ∈ I, P i S) ≤ #I * b := by
  refine (pr_exists_le I P h0 h1).trans ((sum_le_sum hb).trans (le_of_eq ?_))
  rw [sum_const, nsmul_eq_mul]

open Classical in
/-- Under the stated rate, order and binomial tail bounds, the probability that the low-degree set
fails the separation conditions is bounded by the sum of the four configuration estimates. -/
theorem pr_not_scattered_le {n t : ℕ} {p Q : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1 / 2) (hn : 5 ≤ n)
    (hQ : 8 * binC (n - 2) p t ≤ Q) :
    pr (completeBoard n) p (fun S => ¬ ((∀ x ∈ lowSet S t, ∀ y ∈ lowSet S t, s(x, y) ∉ S) ∧
      (∀ v, #{x ∈ lowSet S t | s(x, v) ∈ S} ≤ 1) ∧
      ∀ a ∉ lowSet S t, #{c | s(a, c) ∈ S ∧ ∃ x ∈ lowSet S t, s(x, c) ∈ S} ≤ 1)) ≤
      n ^ 2 * (p * Q ^ 2) + (n ^ 3 * (p ^ 2 * Q ^ 2) + (n ^ 5 * (p ^ 4 * Q ^ 2) +
        n ^ 4 * (p ^ 4 * Q))) := by
  have hp1 : p ≤ 1 := by linarith
  have hb0 : 0 ≤ binC (n - 2) p t := by rw [binC_eq_pr]; exact pr_nonneg h0 hp1
  have hQ0 : 0 ≤ Q := by linarith
  have hconf : ∀ (V Y : Finset (Fin n)) (F : Finset (Sym2 (Fin n))), F ⊆ completeBoard n →
      (∀ e ∈ F, ∀ v ∈ e, v ∈ V) → Y ⊆ V → #V ≤ 3 + 2 → pr (completeBoard n) p
        (fun S => F ⊆ S ∧ ∀ y ∈ Y, #{u | s(y, u) ∈ S} ≤ t) ≤ p ^ #F * Q ^ #Y := by
    intro V Y F hF hFV hY hV
    refine (pr_config_le h0 h1 hF hFV hY hV hn).trans ?_
    gcongr
    linarith
  -- the four configurations
  let I₁ : Finset (Fin n × Fin n) := {a | a.1 ≠ a.2}
  let I₂ : Finset (Fin n × Fin n × Fin n) := {a | a.1 ≠ a.2.1 ∧ a.1 ≠ a.2.2 ∧ a.2.1 ≠ a.2.2}
  let I₃ : Finset (Fin n × Fin n × Fin n × Fin n × Fin n) :=
    {a | [a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2].Nodup}
  let I₄ : Finset (Fin n × Fin n × Fin n × Fin n) := {a | [a.1, a.2.1, a.2.2.1, a.2.2.2].Nodup}
  let P₁ : Fin n × Fin n → Finset (Sym2 (Fin n)) → Prop := fun a S =>
    ({s(a.1, a.2)} : Finset (Sym2 (Fin n))) ⊆ S ∧
      ∀ y ∈ ({a.1, a.2} : Finset (Fin n)), #{u | s(y, u) ∈ S} ≤ t
  let P₂ : Fin n × Fin n × Fin n → Finset (Sym2 (Fin n)) → Prop := fun a S =>
    ({s(a.1, a.2.2), s(a.2.1, a.2.2)} : Finset (Sym2 (Fin n))) ⊆ S ∧
      ∀ y ∈ ({a.1, a.2.1} : Finset (Fin n)), #{u | s(y, u) ∈ S} ≤ t
  let P₃ : Fin n × Fin n × Fin n × Fin n × Fin n → Finset (Sym2 (Fin n)) → Prop := fun a S =>
    ({s(a.1, a.2.2.1), s(a.2.2.1, a.2.2.2.1), s(a.2.2.2.1, a.2.2.2.2), s(a.2.2.2.2, a.2.1)} :
      Finset (Sym2 (Fin n))) ⊆ S ∧
      ∀ y ∈ ({a.1, a.2.1} : Finset (Fin n)), #{u | s(y, u) ∈ S} ≤ t
  let P₄ : Fin n × Fin n × Fin n × Fin n → Finset (Sym2 (Fin n)) → Prop := fun a S =>
    ({s(a.1, a.2.1), s(a.2.1, a.2.2.1), s(a.2.2.1, a.2.2.2), s(a.2.2.2, a.1)} :
      Finset (Sym2 (Fin n))) ⊆ S ∧ ∀ y ∈ ({a.1} : Finset (Fin n)), #{u | s(y, u) ∈ S} ≤ t
  have c5 : ∀ a b c d e : Fin n, #({a, b, c, d, e} : Finset (Fin n)) ≤ 3 + 2 := fun a b c d e =>
    (card_insert_le _ _).trans (Nat.succ_le_succ card_le_four)
  have b₁ : ∀ a ∈ I₁, pr (completeBoard n) p (P₁ a) ≤ p * Q ^ 2 := by
    intro a ha
    have h2 : a.1 ≠ a.2 := (mem_filter.mp ha).2
    have h3 := hconf {a.1, a.2} {a.1, a.2} {s(a.1, a.2)} (by simpa [mem_completeBoard] using h2)
      (by simp) Subset.rfl (card_le_two.trans (by norm_num))
    rwa [card_singleton, card_pair h2, pow_one] at h3
  have b₂ : ∀ a ∈ I₂, pr (completeBoard n) p (P₂ a) ≤ p ^ 2 * Q ^ 2 := by
    rintro ⟨x, y, v⟩ ha
    obtain ⟨h2, h3, h4⟩ : x ≠ y ∧ x ≠ v ∧ y ≠ v := (mem_filter.mp ha).2
    have h5 := hconf {x, y, v} {x, y} {s(x, v), s(y, v)}
      (by
        intro e he
        rw [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> exact mem_completeBoard.mpr ‹_›)
      (by simp) (by intro z; simp; tauto) (card_le_three.trans (by norm_num))
    have h6 : #({s(x, v), s(y, v)} : Finset (Sym2 (Fin n))) = 2 := card_pair fun h => by
      rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
      · exact h2 h
      · exact h3 h
    rw [h6, card_pair h2] at h5
    exact h5
  have b₃ : ∀ a ∈ I₃, pr (completeBoard n) p (P₃ a) ≤ p ^ 4 * Q ^ 2 := by
    rintro ⟨x, y, c, z, d⟩ ha
    have h2 : [x, y, c, z, d].Nodup := (mem_filter.mp ha).2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
      List.nodup_nil, and_true] at h2
    obtain ⟨⟨h3, h4, h5, h6⟩, ⟨h7, h8, h9⟩, ⟨h10, h11⟩, h12⟩ := h2
    have h13 := hconf {x, y, c, z, d} {x, y} {s(x, c), s(c, z), s(z, d), s(d, y)}
      (by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> refine mem_completeBoard.mpr ?_
        · exact h4
        · exact h10
        · exact h12
        · exact fun h => h9 h.symm)
      (by simp) (by intro w; simp; tauto) (c5 _ _ _ _ _)
    have h14 : #({s(x, c), s(c, z), s(z, d), s(d, y)} : Finset (Sym2 (Fin n))) = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
        · exact h12 h
        · exact h8 h.symm
      · simp only [mem_insert, mem_singleton, not_or]
        constructor <;> intro h <;> rcases Sym2.eq_iff.mp h with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact h10 h
        · exact h11 h
        · exact h11 h
        · exact h7 h.symm
      · simp only [mem_insert, mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases Sym2.eq_iff.mp h with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact h4 h
        · exact h5 h
        · exact h5 h
        · exact h6 h
        · exact h6 h
        · exact h3 h
    rw [h14, card_pair h3] at h13
    exact h13
  have b₄ : ∀ a ∈ I₄, pr (completeBoard n) p (P₄ a) ≤ p ^ 4 * Q := by
    rintro ⟨x, c, z, d⟩ ha
    have h2 : [x, c, z, d].Nodup := (mem_filter.mp ha).2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_iff,
      List.nodup_nil, and_true] at h2
    obtain ⟨⟨h3, h4, h5⟩, ⟨h6, h7⟩, h8⟩ := h2
    have h13 := hconf {x, c, z, d} {x} {s(x, c), s(c, z), s(z, d), s(d, x)}
      (by
        intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl <;> refine mem_completeBoard.mpr ?_
        · exact h3
        · exact h6
        · exact h8
        · exact fun h => h5 h.symm)
      (by simp) (by intro w; simp; tauto) (card_le_four.trans (by norm_num))
    have h14 : #({s(x, c), s(c, z), s(z, d), s(d, x)} : Finset (Sym2 (Fin n))) = 4 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨h, -⟩ | ⟨h, -⟩
        · exact h8 h
        · exact h4 h.symm
      · simp only [mem_insert, mem_singleton, not_or]
        constructor <;> intro h <;> rcases Sym2.eq_iff.mp h with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact h6 h
        · exact h7 h
        · exact h7 h
        · exact h3 h.symm
      · simp only [mem_insert, mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩ <;> intro h <;> rcases Sym2.eq_iff.mp h with ⟨h, h'⟩ | ⟨h, h'⟩
        · exact h3 h
        · exact h4 h
        · exact h4 h
        · exact h5 h
        · exact h5 h
        · exact h7 h'
    rw [h14, card_singleton, pow_one] at h13
    exact h13
  have hcard : ∀ {ι : Type} [Fintype ι] (I : Finset ι) (N : ℕ), Fintype.card ι = N →
      ∀ b : ℝ, 0 ≤ b →
      (#I : ℝ) * b ≤ (N : ℝ) * b := fun I N hN b hb => by
    have : #I ≤ N := by rw [← hN]; exact card_le_univ I
    gcongr
  have s₁ := (pr_exists_card_le h0 hp1 I₁ P₁ b₁).trans (hcard I₁ (n ^ 2) (by simp [pow_two]) _
    (by positivity))
  have s₂ := (pr_exists_card_le h0 hp1 I₂ P₂ b₂).trans (hcard I₂ (n ^ 3) (by simp; ring) _
    (by positivity))
  have s₃ := (pr_exists_card_le h0 hp1 I₃ P₃ b₃).trans (hcard I₃ (n ^ 5) (by simp; ring) _
    (by positivity))
  have s₄ := (pr_exists_card_le h0 hp1 I₄ P₄ b₄).trans (hcard I₄ (n ^ 4) (by simp; ring) _
    (by positivity))
  push_cast at s₁ s₂ s₃ s₄
  refine le_trans (pr_mono h0 hp1 fun S hS hno => ?_) ((pr_or_le h0 hp1).trans (add_le_add s₁
    ((pr_or_le h0 hp1).trans (add_le_add s₂ ((pr_or_le h0 hp1).trans (add_le_add s₃ s₄))))))
  by_contra hall
  simp only [not_or] at hall
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hall
  have hne : ∀ x y, s(x, y) ∈ S → x ≠ y := fun x y h => mem_completeBoard.mp (hS h)
  have low : ∀ x ∈ lowSet S t, #{u | s(x, u) ∈ S} ≤ t := fun x hx => mem_lowSet.mp hx
  have k₁ : ∀ x ∈ lowSet S t, ∀ y ∈ lowSet S t, s(x, y) ∉ S := by
    intro x hx y hy h
    refine e₁ ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hne x y h⟩, ?_, ?_⟩
    · intro e he; rw [mem_singleton] at he; exact he ▸ h
    · intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact low _ hx
      · exact low _ hy
  have k₂ : ∀ v, ∀ x ∈ lowSet S t, ∀ y ∈ lowSet S t, s(x, v) ∈ S → s(y, v) ∈ S → x = y := by
    intro v x hx y hy h h'
    by_contra hxy
    refine e₂ ⟨(x, y, v), mem_filter.mpr ⟨mem_univ _, hxy, hne _ _ h, hne _ _ h'⟩, ?_, ?_⟩
    · intro e he
      rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact h
      · exact h'
    · intro z hz
      rw [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact low _ hx
      · exact low _ hy
  refine hno ⟨k₁, fun v => card_le_one.mpr fun x hx y hy => ?_, fun a ha => card_le_one.mpr
    fun c hc d hd => ?_⟩
  · obtain ⟨h2, h3⟩ := mem_filter.mp hx
    obtain ⟨h4, h5⟩ := mem_filter.mp hy
    exact k₂ v x h2 y h4 h3 h5
  · obtain ⟨-, h2, x, hx, h3⟩ := mem_filter.mp hc
    obtain ⟨-, h4, y, hy, h5⟩ := mem_filter.mp hd
    by_contra hcd
    have hxa : x ≠ a := fun h => ha (h ▸ hx)
    have hya : y ≠ a := fun h => ha (h ▸ hy)
    have hxc := hne _ _ h3
    have hyd := hne _ _ h5
    have hac := hne _ _ h2
    have had := hne _ _ h4
    have hyc : y ≠ c := fun h => k₁ x hx y hy (h ▸ h3)
    have hxd : x ≠ d := fun h => k₁ y hy x hx (h ▸ h5)
    by_cases hxy : x = y
    · subst hxy
      refine e₄ ⟨(x, c, a, d), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_iff,
          List.nodup_nil, and_true]
        exact ⟨⟨hxc, hxa, hxd⟩, ⟨hac.symm, hcd⟩, had⟩
      · intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact h3
        · rw [Sym2.eq_swap]; exact h2
        · exact h4
        · rw [Sym2.eq_swap]; exact h5
      · intro z hz; rw [mem_singleton] at hz; exact hz ▸ low _ hx
    · refine e₃ ⟨(x, y, c, a, d), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_iff,
          List.nodup_nil, and_true]
        exact ⟨⟨hxy, hxc, hxa, hxd⟩, ⟨hyc, hya, hyd⟩, ⟨hac.symm, hcd⟩, had⟩
      · intro e he
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl | rfl | rfl
        · exact h3
        · rw [Sym2.eq_swap]; exact h2
        · exact h4
        · rw [Sym2.eq_swap]; exact h5
      · intro z hz
        rw [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact low _ hx
        · exact low _ hy

/-- The pairs inside a set of vertices. -/
noncomputable def pairsIn {n : ℕ} (U : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (completeBoard n).filter fun e => ∀ v ∈ e, v ∈ U

/-- The number of board pairs inside `U` is at most the square of its size. -/
theorem card_pairsIn_le {n : ℕ} (U : Finset (Fin n)) : #(pairsIn U) ≤ #U * #U := by
  classical
  rw [← card_product]
  refine (card_le_card (t := (U ×ˢ U).image fun a => s(a.1, a.2))
    fun e he => ?_).trans card_image_le
  obtain ⟨-, h⟩ := mem_filter.mp he
  obtain ⟨a, rfl⟩ := Sym2.mk_surjective e
  exact mem_image_of_mem _ (mem_product.mpr
    ⟨h _ (Sym2.mem_mk_left _ _), h _ (Sym2.mem_mk_right _ _)⟩)

open Classical in
/-- Intersecting a board subset with the pairs inside `U` retains precisely the pairs with both
endpoints in `U`. -/
theorem inter_pairsIn {n : ℕ} {S : Finset (Sym2 (Fin n))} (hS : S ⊆ completeBoard n)
    (U : Finset (Fin n)) : S ∩ pairsIn U = {e ∈ S | ∀ v ∈ e, v ∈ U} := by
  ext e
  simp only [pairsIn, mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hS h.1, h.2⟩⟩

/-- If `y ≥ 0` and `ny ≤ 1`, the sum of `y ^ #U` over nonempty subsets of `Fin n` is at most `2ny`.
-/
theorem sum_pow_card_le {n : ℕ} {y : ℝ} (hy : 0 ≤ y) (hny : n * y ≤ 1) :
    ∑ U ∈ (univ : Finset (Finset (Fin n))) with U.Nonempty, y ^ #U ≤ 2 * (n * y) := by
  classical
  have h1 : ∑ U : Finset (Fin n), y ^ #U = (y + 1) ^ n := by
    have h2 := prod_add (fun _ : Fin n => y) (fun _ => 1) univ
    simp only [prod_const, one_pow, mul_one, powerset_univ, card_univ, Fintype.card_fin] at h2
    exact h2.symm
  have h2 : ∑ U ∈ (univ : Finset (Finset (Fin n))) with ¬ U.Nonempty, y ^ #U = 1 := by
    have : ({U ∈ (univ : Finset (Finset (Fin n))) | ¬ U.Nonempty}) = {∅} := by
      ext U; simp
    rw [this, sum_singleton, card_empty, pow_zero]
  have h3 := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n))) (fun U => U.Nonempty)
    fun U => y ^ #U
  have h4 : (y + 1) ^ n ≤ Real.exp (n * y) := by
    rw [Real.exp_nat_mul]; gcongr; exact Real.add_one_le_exp y
  have h5 : Real.exp (n * y) ≤ 1 + 2 * (n * y) := by
    have h6 : 0 ≤ n * y := by positivity
    have h7 := Real.abs_exp_sub_one_le (x := n * y) (by rw [abs_of_nonneg h6]; exact hny)
    rw [abs_of_nonneg h6] at h7
    linarith [(abs_le.mp h7).2]
  linarith

open Classical in
/-- Under the given size and density bounds, the probability that some set of at most `N₁` vertices
spans more than three halves its size in pairs is at most `2 exp (-l / 16)`. -/
theorem pr_not_few_le {n N₁ : ℕ} {p l K : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl : l = Real.log n)
    (hn : 1 ≤ n) (hl1 : 1 ≤ l) (hp : p * n ≤ K * l)
    (hN : 16 * K * N₁ ≤ Real.exp (l / 4)) (hl2 : 32 ≤ l) :
    pr (completeBoard n) p (fun S => ¬ ∀ U : Finset (Fin n), #U ≤ N₁ →
      2 * #{e ∈ S | ∀ v ∈ e, v ∈ U} ≤ 3 * #U) ≤ 2 * Real.exp (-(l / 16)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hln : Real.exp l = n := by rw [hl, Real.exp_log hn0]
  obtain ⟨y, hy⟩ : ∃ y, y = Real.exp (-(17 / 16 * l)) := ⟨_, rfl⟩
  have hny : n * y = Real.exp (-(l / 16)) := by
    rw [hy, ← hln, ← Real.exp_add]; ring_nf
  let I : Finset (Finset (Fin n)) := {U | U.Nonempty ∧ #U ≤ N₁}
  have hone : ∀ U ∈ I, pr (completeBoard n) p (fun S => (3 * #U : ℝ) / 2 ≤ #(S ∩ pairsIn U)) ≤
      y ^ #U := by
    intro U hU
    obtain ⟨-, h2, h3⟩ := mem_filter.mp hU
    refine (pr_card_ge_le (t := 3 / 4 * l) h0 h1 (by positivity)).trans ?_
    rw [hy, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have h4 : (#(pairsIn U) : ℝ) ≤ #U * #U := by exact_mod_cast card_pairsIn_le U
    have h5 : (#U : ℝ) ≤ N₁ := by exact_mod_cast h3
    have h6 : p * #(pairsIn U) * Real.exp (3 / 4 * l) ≤ l / 16 * #U := by
      have h7 : p * N₁ * Real.exp (3 / 4 * l) ≤ l / 16 := by
        have h8 : Real.exp (3 / 4 * l) * Real.exp (l / 4) = n := by
          rw [← hln, ← Real.exp_add]; ring_nf
        have h9 : 16 * K * N₁ * Real.exp (3 / 4 * l) ≤ n := by
          rw [← h8, mul_comm (Real.exp (3 / 4 * l))]; gcongr
        have h10 : p * n * (16 * (N₁ * Real.exp (3 / 4 * l))) ≤
            K * l * (16 * (N₁ * Real.exp (3 / 4 * l))) := by gcongr
        have h11 : l * (16 * K * N₁ * Real.exp (3 / 4 * l)) ≤ l * n := by gcongr
        have h12 : n * (p * N₁ * Real.exp (3 / 4 * l)) ≤ n * (l / 16) := by linarith
        exact le_of_mul_le_mul_left h12 hn0
      calc p * #(pairsIn U) * Real.exp (3 / 4 * l) ≤ p * (N₁ * #U) * Real.exp (3 / 4 * l) := by
            gcongr
            exact h4.trans (by gcongr)
        _ = p * N₁ * Real.exp (3 / 4 * l) * #U := by ring
        _ ≤ _ := by gcongr
    linarith
  refine (pr_mono h0 h1 fun S hS hno => ?_).trans ((pr_exists_le I _ h0 h1).trans
    ((sum_le_sum hone).trans (le_trans ?_ (le_trans (sum_pow_card_le (n := n) (y := y)
      (by rw [hy]; positivity) ?_) (le_of_eq (by rw [hny]))))))
  · push Not at hno
    obtain ⟨U, h2, h3⟩ := hno
    refine ⟨U, mem_filter.mpr ⟨mem_univ _, ?_, h2⟩, ?_⟩
    · rw [nonempty_iff_ne_empty]
      rintro rfl
      have h4 : #{e ∈ S | ∀ v ∈ e, v ∈ (∅ : Finset (Fin n))} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro e _ h
        obtain ⟨⟨a, b⟩, rfl⟩ := Sym2.mk_surjective e
        exact absurd (h a (Sym2.mem_mk_left _ _)) (notMem_empty a)
      rw [h4] at h3
      simp at h3
    · rw [inter_pairsIn hS]
      have h4 : (3 * #U : ℝ) < 2 * #{e ∈ S | ∀ v ∈ e, v ∈ U} := by exact_mod_cast h3
      linarith
  · exact sum_le_sum_of_subset_of_nonneg (fun U hU => mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hU).2.1⟩) fun _ _ _ => by rw [hy]; positivity
  · rw [hny]; exact Real.exp_le_one_iff.mpr (by linarith)

open Classical in
/-- Under the logarithmic size and density bounds, the probability that some set of at most `L`
vertices spans more pairs than vertices satisfies the stated exponential estimate. -/
theorem pr_not_cyc_le {n L : ℕ} {p l K : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (hl : l = Real.log n)
    (hn : 1 ≤ n) (hl1 : 1 ≤ l) (hK : 0 ≤ K) (hp : p * n ≤ K * l) :
    pr (completeBoard n) p (fun S => ¬ ∀ U : Finset (Fin n), #U ≤ L →
      #{e ∈ S | ∀ v ∈ e, v ∈ U} ≤ #U) ≤
      3 * Real.exp (K * L ^ 2 + (L + 1) * Real.log l - l) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hln : Real.exp l = n := by rw [hl, Real.exp_log hn0]
  have hl0 : 0 < l := by linarith
  have hll : 0 ≤ Real.log l := Real.log_nonneg hl1
  have hlle : Real.log l ≤ l := (Real.log_le_sub_one_of_pos hl0).trans (by linarith)
  obtain ⟨c, hc⟩ : ∃ c, c = Real.exp (K * L ^ 2 + (L + 1) * Real.log l - l) := ⟨_, rfl⟩
  let I : Finset (Finset (Fin n)) := {U | #U ≤ L}
  have hone : ∀ U ∈ I, pr (completeBoard n) p (fun S => (#U : ℝ) + 1 ≤ #(S ∩ pairsIn U)) ≤
      c * (1 / n) ^ #U := by
    intro U hU
    have h3 : (#U : ℝ) ≤ L := by exact_mod_cast (mem_filter.mp hU).2
    refine (pr_card_ge_le (t := l - Real.log l) h0 h1 (by linarith)).trans ?_
    have h5 : (1 / (n : ℝ)) ^ #U = Real.exp (-(l * #U)) := by
      rw [← hln, one_div, ← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
    rw [hc, h5, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h4 : (#(pairsIn U) : ℝ) ≤ L ^ 2 := by
      have : (#(pairsIn U) : ℝ) ≤ #U * #U := by exact_mod_cast card_pairsIn_le U
      refine this.trans ?_
      rw [pow_two]; gcongr
    have h6 : p * #(pairsIn U) * Real.exp (l - Real.log l) ≤ K * L ^ 2 := by
      rw [Real.exp_sub, hln, Real.exp_log hl0]
      calc p * #(pairsIn U) * (n / l) = p * n / l * #(pairsIn U) := by ring
        _ ≤ K * l / l * L ^ 2 := by gcongr
        _ = _ := by field_simp
    have h7 : (#U : ℝ) * Real.log l ≤ L * Real.log l := by gcongr
    linarith
  refine (pr_mono h0 h1 fun S hS hno => ?_).trans ((pr_exists_le I _ h0 h1).trans
    ((sum_le_sum hone).trans ?_))
  · push Not at hno
    obtain ⟨U, h2, h3⟩ := hno
    refine ⟨U, mem_filter.mpr ⟨mem_univ _, h2⟩, ?_⟩
    rw [inter_pairsIn hS]
    exact_mod_cast h3
  · rw [← mul_sum, ← hc, mul_comm]
    have hc0 : 0 < c := by rw [hc]; exact Real.exp_pos _
    gcongr
    have h2 : ∑ U ∈ I, (1 / (n : ℝ)) ^ #U ≤ ∑ U : Finset (Fin n), (1 / (n : ℝ)) ^ #U :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    have h3 := sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin n))) (fun U => U.Nonempty)
      fun U => (1 / (n : ℝ)) ^ #U
    have h4 : ∑ U ∈ (univ : Finset (Finset (Fin n))) with ¬ U.Nonempty, (1 / (n : ℝ)) ^ #U = 1 := by
      have : ({U ∈ (univ : Finset (Finset (Fin n))) | ¬ U.Nonempty}) = {∅} := by
        ext U; simp
      rw [this, sum_singleton, card_empty, pow_zero]
    have h5 := sum_pow_card_le (n := n) (y := 1 / n) (by positivity)
      (le_of_eq (by field_simp))
    have h6 : (n : ℝ) * (1 / n) = 1 := by field_simp
    rw [h6] at h5
    linarith

open Classical in
/-- For `0 ≤ p ≤ 1` and `t ≥ 0`, the probability of a vertex of degree at least `D` is at most
`n exp (pn exp t - t D)`. -/
theorem pr_large_degree_le {n : ℕ} {p t D : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (ht : 0 ≤ t) :
    pr (completeBoard n) p (fun S => ∃ v, D ≤ #{u | s(v, u) ∈ S}) ≤
      n * Real.exp (p * n * Real.exp t - t * D) := by
  have hone : ∀ v ∈ (univ : Finset (Fin n)), pr (completeBoard n) p
      (fun S => D ≤ #(S ∩ pairsAt (completeBoard n) v)) ≤ Real.exp (p * n *
        Real.exp t - t * D) := by
    intro v _
    refine (pr_card_ge_le h0 h1 ht).trans (Real.exp_le_exp.mpr ?_)
    have h2 : (#(pairsAt (completeBoard n) v) : ℝ) ≤ n := by
      rw [card_pairsAt]
      have : #{u | s(v, u) ∈ completeBoard n} ≤ #(univ : Finset (Fin n)) := card_filter_le _ _
      rw [card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have h3 : p * #(pairsAt (completeBoard n) v) * Real.exp t ≤ p * n * Real.exp t := by gcongr
    linarith
  have h2 := pr_exists_card_le h0 h1 univ _ hone
  rw [card_univ, Fintype.card_fin] at h2
  refine (pr_mono h0 h1 fun S hS h => ?_).trans h2
  obtain ⟨v, hv⟩ := h
  refine ⟨v, mem_univ _, ?_⟩
  rw [inter_pairsAt hS, card_pairsAt]
  exact hv

end MathlibExt.GraphTheory.HamiltonCyclePacking
