/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ColourSplit
public import MathlibExt.GraphTheory.HamiltonCyclePacking.MinVertexSplit

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import Mathlib.Tactic

/-!
# The joint law of two degrees of a random graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- The weight `m.choose i * p ^ i * (1 - p) ^ (m - i)`, with subtraction in the natural numbers. -/
noncomputable def binW (m : ℕ) (p : ℝ) (i : ℕ) : ℝ := m.choose i * p ^ i * (1 - p) ^ (m - i)

/-- Binomial weights are nonnegative for `0 ≤ p ≤ 1`. -/
theorem binW_nonneg {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : ℕ) : 0 ≤ binW m p i := by
  have : 0 ≤ 1 - p := by linarith
  unfold binW; positivity

/-- The product-weight expectation of a function of subset size is its sum against the binomial
weights for `#E` trials. -/
theorem ex_card_eq {α : Type*} (E : Finset α) (p : ℝ) (g : ℕ → ℝ) :
    ex E p (fun S => g #S) = ∑ i ∈ range (#E + 1), binW #E p i * g i := by
  unfold ex
  rw [sum_powerset_apply_card (fun i => p ^ i * (1 - p) ^ (#E - i) * g i)]
  refine sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  unfold binW
  ring

/-- The sum of binomial weights through `t`, inclusive. For `p ∈ [0, 1]` this is the probability
of at most `t` successes in `m` independent trials of success probability `p`. -/
noncomputable def binC (m : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), if i ≤ t then binW m p i else 0

/-- The pairs at `u` other than `{u, v}`. -/
private def starWithout {n : ℕ} (u v : Fin (n + 1)) : Finset (Sym2 (Fin (n + 1))) :=
  ({x | x ≠ u ∧ x ≠ v} : Finset (Fin (n + 1))).image fun x => s(u, x)

private theorem mem_starWithout {n : ℕ} {u v x y : Fin (n + 1)} :
    s(x, y) ∈ starWithout u v ↔ x ≠ y ∧ ((x = u ∧ y ≠ v) ∨ (y = u ∧ x ≠ v)) := by
  simp only [starWithout, mem_image, mem_filter, mem_univ, true_and, Sym2.eq_iff]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨h1.symm, .inl ⟨rfl, h2⟩⟩
    · exact ⟨h1, .inr ⟨rfl, h2⟩⟩
  · rintro ⟨h, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
    · exact ⟨y, ⟨h.symm, h2⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨x, ⟨h, h2⟩, .inr ⟨rfl, rfl⟩⟩

private theorem card_starWithout {n : ℕ} {u v : Fin (n + 1)} (h : u ≠ v) :
    #(starWithout u v) = n - 1 := by
  rw [starWithout, card_image_of_injective _ fun a b h => Sym2.congr_right.mp h]
  have h1 : ({x | x ≠ u ∧ x ≠ v} : Finset (Fin (n + 1))) = univ \ {u, v} := by
    ext x; simp
  rw [h1, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair h]
  omega

/- The degree of `u` in terms of the pairs at `u` other than `{u, v}`. -/
private theorem card_nbrs_eq {n : ℕ} {u v : Fin (n + 1)} (huv : u ≠ v)
    {S : Finset (Sym2 (Fin (n + 1)))}
    (hS : S ⊆ completeBoard (n + 1)) :
    #{x | s(u, x) ∈ S} = #(S ∩ starWithout u v) + if s(u, v) ∈ S then 1 else 0 := by
  have h1 : #(S ∩ starWithout u v) = #{x | s(u, x) ∈ S ∧ x ≠ v} := by
    symm
    refine card_bij (fun x _ => s(u, x)) (fun x hx => ?_) (fun x _ y _ h => Sym2.congr_right.mp h)
      fun e he => ?_
    · obtain ⟨h2, h3⟩ := (mem_filter.mp hx).2
      exact mem_inter.mpr ⟨h2, mem_starWithout.mpr ⟨mem_completeBoard.mp (hS h2), .inl ⟨rfl, h3⟩⟩⟩
    · obtain ⟨h2, h3⟩ := mem_inter.mp he
      obtain ⟨x, hx, rfl⟩ := mem_image.mp h3
      exact ⟨x, mem_filter.mpr ⟨mem_univ _, h2, (mem_filter.mp hx).2.2⟩, rfl⟩
  rw [h1]
  by_cases h : s(u, v) ∈ S
  · rw [ite_eq_left h]
    have h2 : ({x | s(u, x) ∈ S} : Finset (Fin (n + 1))) =
        insert v ({x | s(u, x) ∈ S ∧ x ≠ v} : Finset (Fin (n + 1))) := by
      ext x
      rw [mem_insert, mem_filter, mem_filter]
      by_cases hx : x = v
      · subst hx; simp [h]
      · simp [hx]
    rw [h2, card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h, add_zero]
    congr 1
    ext x
    rw [mem_filter, mem_filter]
    constructor
    · rintro ⟨h2, h3⟩
      exact ⟨h2, h3, fun h4 => h (h4 ▸ h3)⟩
    · exact fun h2 => ⟨h2.1, h2.2.1⟩

open Classical in
/-- The joint degree weights at distinct vertices of the complete board on `n + 1` vertices are a
mixture of two independent binomial weights with a common zero or one shift. -/
theorem pr_two_degrees {n : ℕ} {u v : Fin (n + 1)} (huv : u ≠ v) (p : ℝ) (Q : ℕ → ℕ → Prop) :
    pr (completeBoard (n + 1)) p (fun S => Q #{x | s(u, x) ∈ S} #{x | s(v, x) ∈ S}) =
      p * (∑ i ∈ range (n - 1 + 1), binW (n - 1) p i * ∑ j ∈ range (n - 1 + 1),
        binW (n - 1) p j * if Q (i + 1) (j + 1) then 1 else 0) +
      (1 - p) * (∑ i ∈ range (n - 1 + 1), binW (n - 1) p i * ∑ j ∈ range (n - 1 + 1),
        binW (n - 1) p j * if Q i j then 1 else 0) := by
  set R : Finset (Sym2 (Fin (n + 1))) :=
    ((completeBoard (n + 1)).erase s(u, v)) \ (starWithout u v ∪ starWithout v u) with hR
  have hsu : starWithout u v ⊆ (completeBoard (n + 1)).erase s(u, v) := by
    intro e he
    induction e with | _ x y
    obtain ⟨h1, h2⟩ := mem_starWithout.mp he
    refine mem_erase.mpr ⟨fun h3 => ?_, mem_completeBoard.mpr h1⟩
    rcases Sym2.eq_iff.mp h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases h2 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · exact h7 h5
    · exact huv (h6.symm.trans h5)
    · exact huv (h6.symm.trans h4)
    · exact h7 h4
  have hsv : starWithout v u ⊆ (completeBoard (n + 1)).erase s(u, v) := by
    intro e he
    induction e with | _ x y
    obtain ⟨h1, h2⟩ := mem_starWithout.mp he
    refine mem_erase.mpr ⟨fun h3 => ?_, mem_completeBoard.mpr h1⟩
    rcases Sym2.eq_iff.mp h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases h2 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · exact huv (h4.symm.trans h6)
    · exact h7 h4
    · exact h7 h5
    · exact huv (h5.symm.trans h6)
  have hd1 : Disjoint (starWithout u v) (starWithout v u) := by
    rw [disjoint_left]
    intro e he he'
    induction e with | _ x y
    obtain ⟨h1, h2⟩ := mem_starWithout.mp he
    obtain ⟨-, h3⟩ := mem_starWithout.mp he'
    rcases h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rcases h3 with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · exact huv (h4.symm.trans h6)
    · exact h5 h6
    · exact h5 h6
    · exact huv (h4.symm.trans h6)
  have hd2 : Disjoint (starWithout u v) (starWithout v u ∪ R) := by
    rw [disjoint_union_right]
    refine ⟨hd1, disjoint_left.mpr fun e he he' => (mem_sdiff.mp he').2 (mem_union_left _ he)⟩
  have hd3 : Disjoint (starWithout v u) R :=
    disjoint_left.mpr fun e he he' => (mem_sdiff.mp he').2 (mem_union_right _ he)
  have hboard : completeBoard (n + 1) =
      insert s(u, v) (starWithout u v ∪ (starWithout v u ∪ R)) := by
    have h1 : starWithout u v ∪ (starWithout v u ∪ R) = (completeBoard (n + 1)).erase s(u, v) := by
      rw [← union_assoc, hR, union_sdiff_of_subset (union_subset hsu hsv)]
    rw [h1, insert_erase (mem_completeBoard.mpr huv)]
  have hnot : s(u, v) ∉ starWithout u v ∪ (starWithout v u ∪ R) := by
    have h1 : starWithout u v ∪ (starWithout v u ∪ R) = (completeBoard (n + 1)).erase s(u, v) := by
      rw [← union_assoc, hR, union_sdiff_of_subset (union_subset hsu hsv)]
    rw [h1]
    exact notMem_erase _ _
  -- the degrees after the decomposition
  have hdeg : ∀ (T : Finset (Sym2 (Fin (n + 1)))) (S₁ S₂ S₃ : Finset (Sym2 (Fin (n + 1)))),
      S₁ ⊆ starWithout u v → S₂ ⊆ starWithout v u → S₃ ⊆ R →
      (T = insert s(u, v) (S₁ ∪ (S₂ ∪ S₃)) →
        #{x | s(u, x) ∈ T} = #S₁ + 1 ∧ #{x | s(v, x) ∈ T} = #S₂ + 1) ∧
      (T = S₁ ∪ (S₂ ∪ S₃) → #{x | s(u, x) ∈ T} = #S₁ ∧ #{x | s(v, x) ∈ T} = #S₂) := by
    intro T S₁ S₂ S₃ h1 h2 h3
    have hsub : S₁ ∪ (S₂ ∪ S₃) ⊆ completeBoard (n + 1) := by
      rw [hboard]
      exact (union_subset_union h1 (union_subset_union h2 h3)).trans (subset_insert _ _)
    have hn' : s(u, v) ∉ S₁ ∪ (S₂ ∪ S₃) := fun h =>
      hnot (union_subset_union h1 (union_subset_union h2 h3) h)
    have hi1 : (S₁ ∪ (S₂ ∪ S₃)) ∩ starWithout u v = S₁ := by
      ext e
      rw [mem_inter, mem_union, mem_union]
      constructor
      · rintro ⟨h | h | h, h4⟩
        · exact h
        · exact absurd (h2 h) (disjoint_left.mp hd1 h4)
        · exact absurd (mem_union_left _ h4) (mem_sdiff.mp (h3 h)).2
      · exact fun h => ⟨.inl h, h1 h⟩
    have hi2 : (S₁ ∪ (S₂ ∪ S₃)) ∩ starWithout v u = S₂ := by
      ext e
      rw [mem_inter, mem_union, mem_union]
      constructor
      · rintro ⟨h | h | h, h4⟩
        · exact absurd h4 (disjoint_left.mp hd1 (h1 h))
        · exact h
        · exact absurd (mem_union_right _ h4) (mem_sdiff.mp (h3 h)).2
      · exact fun h => ⟨.inr (.inl h), h2 h⟩
    have huv1 : s(u, v) ∉ starWithout u v := fun h => by
      obtain ⟨-, h4 | h4⟩ := mem_starWithout.mp h
      · exact h4.2 rfl
      · exact huv h4.1.symm
    have huv2 : s(u, v) ∉ starWithout v u := fun h => by
      obtain ⟨-, h4 | h4⟩ := mem_starWithout.mp h
      · exact huv h4.1
      · exact h4.2 rfl
    constructor
    · rintro rfl
      have hsub' : insert s(u, v) (S₁ ∪ (S₂ ∪ S₃)) ⊆ completeBoard (n + 1) :=
        insert_subset (mem_completeBoard.mpr huv) hsub
      rw [card_nbrs_eq huv hsub', card_nbrs_eq huv.symm hsub', insert_inter_of_notMem huv1,
        insert_inter_of_notMem huv2, hi1, hi2, ite_eq_left (mem_insert_self _ _),
        ite_eq_left (by rw [Sym2.eq_swap]; exact mem_insert_self _ _)]
      exact ⟨rfl, rfl⟩
    · rintro rfl
      rw [card_nbrs_eq huv hsub, card_nbrs_eq huv.symm hsub, hi1, hi2, ite_eq_right hn',
        ite_eq_right (by rw [Sym2.eq_swap]; exact hn'), add_zero, add_zero]
      exact ⟨rfl, rfl⟩
  have hpart : ∀ (Q' : ℕ → ℕ → Prop) (A : Finset (Sym2 (Fin (n + 1))) → Prop),
      (∀ S₁ ⊆ starWithout u v, ∀ S₂ ⊆ starWithout v u, ∀ S₃ ⊆ R,
        (A (S₁ ∪ (S₂ ∪ S₃)) ↔ Q' #S₁ #S₂)) →
      pr (starWithout u v ∪ (starWithout v u ∪ R)) p A =
        ∑ i ∈ range (n - 1 + 1), binW (n - 1) p i * ∑ j ∈ range (n - 1 + 1),
          binW (n - 1) p j * if Q' i j then 1 else 0 := by
    intro Q' A hA
    rw [pr_disjoint_union p hd2]
    have h1 : ∀ S₁ ⊆ starWithout u v, pr (starWithout v u ∪ R) p (fun S₂ => A (S₁ ∪ S₂)) =
        ∑ j ∈ range (n - 1 + 1), binW (n - 1) p j * if Q' #S₁ j then 1 else 0 := by
      intro S₁ hS₁
      rw [pr_disjoint_union p hd3]
      have h2 : ∀ S₂ ⊆ starWithout v u, pr R p (fun S₃ => A (S₁ ∪ (S₂ ∪ S₃))) =
          if Q' #S₁ #S₂ then 1 else 0 := by
        intro S₂ hS₂
        by_cases h3 : Q' #S₁ #S₂
        · rw [ite_eq_left h3, ← pr_true (E := R) (ρ := p)]
          exact pr_congr fun S₃ hS₃ => iff_of_true ((hA S₁ hS₁ S₂ hS₂ S₃ hS₃).mpr h3) trivial
        · rw [ite_eq_right h3]
          unfold pr
          exact sum_eq_zero fun S₃ hS₃ => ite_eq_right fun h4 =>
            h3 ((hA S₁ hS₁ S₂ hS₂ S₃ (mem_powerset.mp hS₃)).mp h4)
      rw [ex_congr h2]
      have h3 := ex_card_eq (starWithout v u) p fun j => if Q' #S₁ j then 1 else 0
      rw [card_starWithout huv.symm] at h3
      exact h3
    rw [ex_congr h1]
    have h3 := ex_card_eq (starWithout u v) p fun i =>
      ∑ j ∈ range (n - 1 + 1), binW (n - 1) p j * if Q' i j then 1 else 0
    rw [card_starWithout huv] at h3
    exact h3
  rw [hboard, pr_insert hnot]
  congr 2
  · refine hpart (fun i j => Q (i + 1) (j + 1)) _ fun S₁ h1 S₂ h2 S₃ h3 => ?_
    obtain ⟨h4, h5⟩ := (hdeg _ S₁ S₂ S₃ h1 h2 h3).1 rfl
    rw [h4, h5]
  · refine hpart Q _ fun S₁ h1 S₂ h2 S₃ h3 => ?_
    obtain ⟨h4, h5⟩ := (hdeg _ S₁ S₂ S₃ h1 h2 h3).2 rfl
    rw [h4, h5]

end MathlibExt.GraphTheory.HamiltonCyclePacking
