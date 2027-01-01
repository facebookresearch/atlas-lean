/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.LocalLemma
public import MathlibExt.GraphTheory.HamiltonCyclePacking.Jumbled
public import Mathlib.Analysis.SpecialFunctions.Exp

import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Subsets that are balanced everywhere and satisfy a global condition
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset

/-- Under the size, overlap and probability bounds, there is a subset satisfying `A` whose
intersection with each `T i` differs in size from `ρ * #(T i)` by less than `t`. -/
theorem exists_balanced_subset {α ι : Type*} [DecidableEq α] [Fintype ι] {E : Finset α}
    {ρ M t : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hM0 : 0 < M) (ht0 : 0 < t) (ht : t ≤ 2 * M)
    (T : ι → Finset α) (hTE : ∀ i, T i ⊆ E) {r m : ℕ} (hr : ∀ i, #(T i) ≤ r) (hρ : ρ * r ≤ M)
    (hm : ∀ p, #{i | p ∈ T i} ≤ m)
    (hsmall : 16 * ((r : ℝ) * m + 1) * Real.exp (-(t ^ 2 / (4 * M))) ≤ 1)
    (A : Finset α → Prop) (hι : 0 < Fintype.card ι)
    (hA : pr E ρ (fun S => ¬ A S) ≤ Real.exp (-(Fintype.card ι : ℝ))) :
    ∃ S ⊆ E, (∀ i, |(#(S ∩ T i) : ℝ) - ρ * #(T i)| < t) ∧ A S := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, x = 4 * Real.exp (-(t ^ 2 / (4 * M))) := ⟨_, rfl⟩
  have he := Real.exp_pos (-(t ^ 2 / (4 * M)))
  have hx0 : 0 < x := by rw [hx]; positivity
  have hrm : (0 : ℝ) ≤ (r : ℝ) * m := by positivity
  have hx1 : 4 * (((r * m : ℕ) : ℝ) + 1) * x ≤ 1 := by
    rw [hx]; push_cast; linarith
  have hx2 : x ≤ 1 / 4 := by
    have : 0 ≤ ((r * m : ℕ) : ℝ) * x := by positivity
    linarith
  have hhalf : 1 / 2 ≤ (1 - x) ^ (r * m) := by
    have h2 := one_add_mul_le_pow (a := -x) (by linarith) (r * m)
    have h3 : 1 + ((r * m : ℕ) : ℝ) * -x = 1 - ((r * m : ℕ) : ℝ) * x := by ring
    rw [h3] at h2
    have h4 : (1 : ℝ) + -x = 1 - x := by ring
    rw [h4] at h2
    linarith
  suffices h : ∃ S ⊆ E, (∀ i, ¬ t ≤ |(#(S ∩ T i) : ℝ) - ρ * #(T i)|) ∧ A S by
    obtain ⟨S, h2, h3, h4⟩ := h
    exact ⟨S, h2, fun i => not_le.mp (h3 i), h4⟩
  refine exists_local_global (x := x) (D := r * m) h0 h1 hx0.le (by linarith) T
    (fun i S => t ≤ |(#(S ∩ T i) : ℝ) - ρ * #(T i)|)
    (fun i S => by simp only [inter_assoc, inter_self]) hr hm le_rfl (fun i => ?_) A ?_
  · have h5 : ρ * #(T i) ≤ M := by
      refine le_trans ?_ hρ
      gcongr
      exact_mod_cast hr i
    refine (pr_card_deviation (hTE i) h0 h1 hM0 h5 ht0 ht).trans ?_
    calc 2 * Real.exp (-(t ^ 2 / (4 * M))) = x * (1 / 2) := by rw [hx]; ring
      _ ≤ _ := by gcongr
  · refine hA.trans_lt ?_
    have h5 : Real.exp (-1) < 1 - x := by
      have h6 : Real.exp (-1) < 1 / 2 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.exp_one_gt_d9
        norm_num
        linarith
      linarith
    calc Real.exp (-(Fintype.card ι : ℝ)) = Real.exp (-1) ^ Fintype.card ι := by
          rw [← Real.exp_nat_mul]; ring_nf
      _ < _ := pow_lt_pow_left₀ h5 (Real.exp_pos _).le hι.ne'

/-- The pairs of `E` at the vertex `v`. -/
def pairsAt {n : ℕ} (E : Finset (Sym2 (Fin n))) (v : Fin n) : Finset (Sym2 (Fin n)) :=
  E.filter fun e => v ∈ e

/-- The number of pairs at a vertex is its degree. -/
theorem card_pairsAt {n : ℕ} {E : Finset (Sym2 (Fin n))} (v : Fin n) :
    #(pairsAt E v) = #{u | s(v, u) ∈ E} := by
  symm
  refine card_bij (fun u _ => s(v, u)) (fun u hu => ?_) (fun u _ u' _ h => ?_) fun e he => ?_
  · exact mem_filter.mpr ⟨(mem_filter.mp hu).2, Sym2.mem_mk_left _ _⟩
  · rcases Sym2.eq_iff.mp h with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · obtain ⟨h1, h2⟩ := mem_filter.mp he
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp h2
    exact ⟨u, mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩

/-- For `S ⊆ E`, restricting the pairs of `E` at `v` to `S` gives the pairs of `S` at `v`. -/
theorem inter_pairsAt {n : ℕ} {E S : Finset (Sym2 (Fin n))} (hS : S ⊆ E) (v : Fin n) :
    S ∩ pairsAt E v = pairsAt S v := by
  ext e
  simp only [pairsAt, mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hS h.1, h.2⟩⟩

/-- Each pair belongs to the incident-pair sets of at most two vertices. -/
theorem card_mem_pairsAt {n : ℕ} (E : Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) :
    #{v | e ∈ pairsAt E v} ≤ 2 := by
  obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
  refine (card_le_card (t := {x, y}) fun v hv => ?_).trans card_le_two
  have h := (mem_filter.mp (mem_filter.mp hv).2).2
  rw [mem_insert, mem_singleton]
  exact Sym2.mem_iff.mp h

/-- The increasing pairs from `A` to `C`. -/
def incPairs {n : ℕ} (A C : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((A ×ˢ C).filter fun a => a.1 < a.2).image fun a => s(a.1, a.2)

/-- The number of increasing ordered pairs from `A` to `C` supported by `S` equals the size of the
intersection of `S` with `incPairs A C`. -/
theorem card_inc_filter {n : ℕ} (S : Finset (Sym2 (Fin n))) (A C : Finset (Fin n)) :
    #{a ∈ A ×ˢ C | a.1 < a.2 ∧ s(a.1, a.2) ∈ S} = #(S ∩ incPairs A C) := by
  refine card_bij (fun a _ => s(a.1, a.2)) (fun a ha => ?_) (fun a ha b hb h => ?_) fun e he => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_filter.mp ha
    exact mem_inter.mpr ⟨h3, mem_image.mpr ⟨a, mem_filter.mpr ⟨h1, h2⟩, rfl⟩⟩
  · have h1 := (mem_filter.mp ha).2.1
    have h2 := (mem_filter.mp hb).2.1
    rcases Sym2.eq_iff.mp h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Prod.ext h3 h4
    · rw [h3, h4] at h1
      exact absurd h1 (lt_asymm h2)
  · obtain ⟨h1, h2⟩ := mem_inter.mp he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp h2
    obtain ⟨h3, h4⟩ := mem_filter.mp ha
    exact ⟨a, mem_filter.mpr ⟨h3, h4, h1⟩, rfl⟩

/-- The decreasing pairs in `A × C` supported by `S` are as numerous as the increasing pairs from
`C` to `A` in `S`. -/
theorem card_dec_filter {n : ℕ} (S : Finset (Sym2 (Fin n))) (A C : Finset (Fin n)) :
    #{a ∈ A ×ˢ C | a.2 < a.1 ∧ s(a.1, a.2) ∈ S} = #(S ∩ incPairs C A) := by
  rw [← card_inc_filter]
  refine card_bij (fun a _ => (a.2, a.1)) (fun a ha => ?_) (fun a _ b _ h => ?_) fun b hb => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_filter.mp ha
    obtain ⟨h4, h5⟩ := mem_product.mp h1
    rw [Sym2.eq_swap] at h3
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h5, h4⟩, h2, h3⟩
  · have h1 := Prod.ext_iff.mp h
    exact Prod.ext h1.2 h1.1
  · obtain ⟨h1, h2, h3⟩ := mem_filter.mp hb
    obtain ⟨h4, h5⟩ := mem_product.mp h1
    rw [Sym2.eq_swap] at h3
    exact ⟨(b.2, b.1), mem_filter.mpr ⟨mem_product.mpr ⟨h5, h4⟩, h2, h3⟩, rfl⟩

/-- For a loopless pair set, the ordered count from `A` to `C` is the sum of the increasing counts
in the two directions. -/
theorem pairCount_eq_inc {n : ℕ} {S : Finset (Sym2 (Fin n))} (hS : ∀ e ∈ S, ¬ e.IsDiag)
    (A C : Finset (Fin n)) : pairCount (fun x y => s(x, y) ∈ S) A C =
      #(S ∩ incPairs A C) + #(S ∩ incPairs C A) := by
  classical
  rw [← card_inc_filter, ← card_dec_filter, ← card_union_of_disjoint]
  · unfold pairCount
    congr 1
    ext a
    simp only [mem_filter, mem_union, mem_product]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : a.1 ≠ a.2 := fun h => hS _ h2 (by simpa using h)
      rcases lt_or_gt_of_ne h3 with h4 | h4
      · exact .inl ⟨h1, h4, h2⟩
      · exact .inr ⟨h1, h4, h2⟩
    · rintro (⟨h1, -, h2⟩ | ⟨h1, -, h2⟩) <;> exact ⟨h1, h2⟩
  · rw [disjoint_left]
    intro a ha ha'
    exact lt_asymm (mem_filter.mp ha).2.1 (mem_filter.mp ha').2.1

/-- Under the stated density, size and deviation bounds, the probability that some increasing pair
count differs from its mean by at least `t` is at most `exp (-c n)`. -/
theorem pr_inc_pairs_le {n : ℕ} {E : Finset (Sym2 (Fin n))} {ρ M t : ℝ} (c : ℕ)
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (hM0 : 0 < M) (hM : ρ * #E ≤ M) (ht0 : 0 < t) (ht : t ≤ 2 * M)
    (hbig : ((c : ℝ) + 3) * n + 4 ≤ t ^ 2 / (4 * M)) :
    pr E ρ (fun S => ¬ ∀ A C : Finset (Fin n),
      |(#(S ∩ incPairs A C) : ℝ) - ρ * #(E ∩ incPairs A C)| < t) ≤ Real.exp (-((c : ℝ) * n)) := by
  classical
  let I : Finset (Finset (Fin n) × Finset (Fin n)) := univ
  have hsub : pr E ρ (fun S => ¬ ∀ A C : Finset (Fin n),
      |(#(S ∩ incPairs A C) : ℝ) - ρ * #(E ∩ incPairs A C)| < t) ≤
      pr E ρ (fun S => ∃ P ∈ I, t ≤ |(#(S ∩ (E ∩ incPairs P.1 P.2)) : ℝ) -
        ρ * #(E ∩ incPairs P.1 P.2)|) := by
    refine pr_mono h0 h1 fun S hS h => ?_
    push Not at h
    obtain ⟨A, C, h2⟩ := h
    refine ⟨(A, C), mem_univ _, ?_⟩
    rw [← inter_assoc, inter_eq_left.mpr hS]
    exact h2
  refine hsub.trans ((pr_exists_le _ _ h0 h1).trans ?_)
  have hone : ∀ P ∈ I, pr E ρ (fun S => t ≤ |(#(S ∩ (E ∩ incPairs P.1 P.2)) : ℝ) -
      ρ * #(E ∩ incPairs P.1 P.2)|) ≤ 2 * Real.exp (-(t ^ 2 / (4 * M))) := by
    intro P _
    refine pr_card_deviation inter_subset_left h0 h1 hM0 (le_trans ?_ hM) ht0 ht
    gcongr
    exact inter_subset_left
  refine (sum_le_sum hone).trans ?_
  have hI : (#I : ℝ) = 4 ^ n := by
    have : #I = 4 ^ n := by
      simp only [I, card_univ, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      rw [← mul_pow]
      norm_num
    exact_mod_cast this
  rw [sum_const, nsmul_eq_mul, hI]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have h5 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h6 := Real.exp_one_gt_d9
    rw [h5]; nlinarith
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  calc (4 : ℝ) ^ n * (2 * Real.exp (-(t ^ 2 / (4 * M)))) ≤
      Real.exp 2 ^ n * (Real.exp 1 * Real.exp (-(((c : ℝ) + 3) * n + 4))) := by gcongr
    _ = Real.exp (n * 2 + (1 + -(((c : ℝ) + 3) * n + 4))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    _ ≤ _ := by
        refine Real.exp_le_exp.mpr ?_
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith

end MathlibExt.GraphTheory.HamiltonCyclePacking
