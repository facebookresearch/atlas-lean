/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
import Mathlib.Tactic.Linarith

/-!
# Lower density of the Klarner set

`klarnerSetPositiveLowerDensity_refuted` proves that the Klarner set has lower density zero.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.KlarnerClosureLowerDensityErdosProblem1134Wanted

/-- The smallest set of natural numbers that contains `1` and is closed under `x ↦ 2x + 1`,
`x ↦ 3x + 1` and `x ↦ 6x + 1`: the intersection of all such sets. -/
def klarnerSet : Set ℕ :=
  ⋂₀ {S : Set ℕ | 1 ∈ S ∧ ∀ x ∈ S, 2 * x + 1 ∈ S ∧ 3 * x + 1 ∈ S ∧ 6 * x + 1 ∈ S}

/-- Erdős Problem 1134: the set has positive lower density. -/
def klarnerSetPositiveLowerDensity : Prop :=
  0 < klarnerSet.lowerDensity

section Helpers

open Filter Set

private lemma seed_mem : 1 ∈ klarnerSet :=
  mem_sInter.mpr fun _ h ↦ h.1

private lemma step_mem {x : ℕ} (hx : x ∈ klarnerSet) :
    2 * x + 1 ∈ klarnerSet ∧ 3 * x + 1 ∈ klarnerSet ∧ 6 * x + 1 ∈ klarnerSet :=
  ⟨mem_sInter.mpr fun S h ↦ (h.2 x (mem_sInter.mp hx S h)).1,
    mem_sInter.mpr fun S h ↦ (h.2 x (mem_sInter.mp hx S h)).2.1,
    mem_sInter.mpr fun S h ↦ (h.2 x (mem_sInter.mp hx S h)).2.2⟩

private def affineImage (a b : ℕ) : Set ℕ :=
  (fun x ↦ a * x + b) '' klarnerSet

private lemma klarnerSet_cases {x : ℕ} (hx : x ∈ klarnerSet) :
    x = 1 ∨ x ∈ affineImage 2 1 ∨ x ∈ affineImage 3 1 ∨ x ∈ affineImage 6 1 := by
  let T : Set ℕ := {1} ∪ (affineImage 2 1 ∪ (affineImage 3 1 ∪ affineImage 6 1))
  have hsub : T ⊆ klarnerSet := by
    rintro z (hz | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [mem_singleton_iff.mp hz]
      exact seed_mem
    · exact (step_mem hy).1
    · exact (step_mem hy).2.1
    · exact (step_mem hy).2.2
  have hT : T ∈ {S : Set ℕ | 1 ∈ S ∧
      ∀ y ∈ S, 2 * y + 1 ∈ S ∧ 3 * y + 1 ∈ S ∧ 6 * y + 1 ∈ S} :=
    ⟨Or.inl rfl, fun y hy ↦ ⟨Or.inr (Or.inl ⟨y, hsub hy, rfl⟩),
      Or.inr (Or.inr (Or.inl ⟨y, hsub hy, rfl⟩)),
      Or.inr (Or.inr (Or.inr ⟨y, hsub hy, rfl⟩))⟩⟩
  exact mem_sInter.mp hx T hT

-- Expand the branch with two successive applications of x ↦ 2x + 1.
-- Its 3x + 1 subcase is already covered by the outer 6x + 1 branch.
private lemma klarnerSet_cover :
    klarnerSet ⊆ ({1, 3, 7} : Set ℕ) ∪
      (affineImage 3 1 ∪ (affineImage 6 1 ∪ (affineImage 6 3 ∪
        (affineImage 12 3 ∪ (affineImage 8 7 ∪ affineImage 24 7))))) := by
  intro x hx
  rcases klarnerSet_cases hx with rfl | ⟨y, hy, rfl⟩ | h3 | h6
  · exact Or.inl (Or.inl rfl)
  · rcases klarnerSet_cases hy with rfl | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · exact Or.inl (Or.inr (Or.inl rfl))
    · rcases klarnerSet_cases hz with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · exact Or.inl (Or.inr (Or.inr rfl))
      · right; right; right; right; right; left
        exact ⟨w, hw, by dsimp only; omega⟩
      · right; right; left
        exact ⟨2 * w + 1, (step_mem hw).1, by dsimp only; omega⟩
      · right; right; right; right; right; right
        exact ⟨w, hw, by dsimp only; omega⟩
    · right; right; right; left
      exact ⟨z, hz, by dsimp only; omega⟩
    · right; right; right; right; left
      exact ⟨z, hz, by dsimp only; omega⟩
  · exact Or.inr (Or.inl h3)
  · exact Or.inr (Or.inr (Or.inl h6))

private noncomputable def countBelow (n : ℕ) : ℕ :=
  (klarnerSet ∩ Iio n).ncard

private lemma affineImage_count (a b n : ℕ) (ha : 0 < a) :
    (affineImage a b ∩ Iio n).ncard ≤ countBelow (n / a + 1) := by
  have hsub : affineImage a b ∩ Iio n ⊆
      (fun x ↦ a * x + b) '' (klarnerSet ∩ Iio (n / a + 1)) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
    have hmul : x * a ≤ n := by
      rw [Nat.mul_comm]
      exact (Nat.le_add_right _ _).trans (Nat.le_of_lt (mem_Iio.mp hy))
    exact ⟨x, ⟨hx, Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le ha).2 hmul)⟩, rfl⟩
  have hfinite := (finite_Iio (n / a + 1)).inter_of_right klarnerSet
  exact (ncard_le_ncard hsub (hfinite.image _)).trans (ncard_image_le hfinite)

private lemma ncard_union_bound {s t : Set ℕ} {a b : ℕ}
    (hs : s.ncard ≤ a) (ht : t.ncard ≤ b) : (s ∪ t).ncard ≤ a + b :=
  (ncard_union_le s t).trans (Nat.add_le_add hs ht)

private lemma countBelow_bound (n : ℕ) :
    countBelow n ≤ 3 + (countBelow (n / 3 + 1) + (countBelow (n / 6 + 1) +
      (countBelow (n / 6 + 1) + (countBelow (n / 12 + 1) +
        (countBelow (n / 8 + 1) + countBelow (n / 24 + 1)))))) := by
  have h := ncard_le_ncard (inter_subset_inter_left (Iio n) klarnerSet_cover)
    ((finite_Iio n).inter_of_right _)
  simp only [union_inter_distrib_right] at h
  refine h.trans ?_
  repeat' apply ncard_union_bound
  · refine (ncard_le_ncard inter_subset_left).trans ?_
    have h₁ := ncard_insert_le (1 : ℕ) ({3, 7} : Set ℕ)
    have h₂ := ncard_insert_le (3 : ℕ) ({7} : Set ℕ)
    rw [ncard_singleton] at h₂
    omega
  all_goals exact affineImage_count _ _ _ (by decide)

private lemma countBelow_div_bound {d C : ℝ} (hd : 0 ≤ d)
    (h : ∀ n : ℕ, (countBelow n : ℝ) ≤ d * n + C) (n a : ℕ) (ha : 0 < a) :
    (countBelow (n / a + 1) : ℝ) ≤ d * ((n : ℝ) / a + 1) + C := by
  have hmul : (↑(n / a) : ℝ) * a ≤ n := by exact_mod_cast Nat.div_mul_le_self n a
  have hdiv := (le_div_iff₀ (Nat.cast_pos.mpr ha : (0 : ℝ) < a)).2 hmul
  refine (h _).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  gcongr

-- The reciprocal slopes of the six branches sum to 11/12.
private lemma countBelow_geometric (k : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, (countBelow n : ℝ) ≤ (11 / 12 : ℝ)^k * n + C := by
  induction k with
  | zero =>
    refine ⟨0, fun n ↦ ?_⟩
    have hn := ncard_le_ncard (inter_subset_right : klarnerSet ∩ Iio n ⊆ Iio n)
    rw [ncard_Iio_nat] at hn
    simpa using (Nat.cast_le.mpr hn : (countBelow n : ℝ) ≤ n)
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    have hd : 0 ≤ (11 / 12 : ℝ) ^ k := by positivity
    rw [pow_succ]
    generalize (11 / 12 : ℝ) ^ k = d at hC hd ⊢
    refine ⟨3 + 6 * d + 6 * C, fun n ↦ ?_⟩
    have h3 := countBelow_div_bound hd hC n 3 (by decide)
    have h6 := countBelow_div_bound hd hC n 6 (by decide)
    have h12 := countBelow_div_bound hd hC n 12 (by decide)
    have h8 := countBelow_div_bound hd hC n 8 (by decide)
    have h24 := countBelow_div_bound hd hC n 24 (by decide)
    have hcount := Nat.mono_cast (α := ℝ) (countBelow_bound n)
    push_cast at hcount h3 h6 h12 h8 h24
    linarith only [hcount, h3, h6, h12, h8, h24]

private lemma lowerDensity_le_zero : klarnerSet.lowerDensity ≤ 0 := by
  by_contra! hpos
  let d := klarnerSet.lowerDensity / 2
  have hd : 0 < d := half_pos hpos
  have hlt : d < klarnerSet.lowerDensity := half_lt_self hpos
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hd (show (11 / 12 : ℝ) < 1 by norm_num)
  obtain ⟨C, hC⟩ := countBelow_geometric k
  have hev : ∀ᶠ n : ℕ in atTop, d < klarnerSet.partialDensity univ n :=
    eventually_lt_of_lt_liminf hlt
      (isBoundedUnder_of ⟨0, fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨M, hM⟩ := exists_nat_gt (C / (d - (11 / 12 : ℝ)^k))
  let n := max N (M + 1)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ((Nat.succ_pos M).trans_le (le_max_right _ _))
  have hlarge : C < (n : ℝ) * (d - (11 / 12 : ℝ)^k) := by
    apply (div_lt_iff₀ (sub_pos.mpr hk)).mp
    exact hM.trans_le (Nat.cast_le.mpr ((Nat.le_succ M).trans (le_max_right _ _)))
  have hsmall := hN n (le_max_left _ _)
  simp only [partialDensity, inter_univ, univ_inter, ncard_Iio_nat] at hsmall
  change d < (countBelow n : ℝ) / n at hsmall
  have hcount := (lt_div_iff₀ hn).mp hsmall
  nlinarith only [hcount, hlarge, hC n]

end Helpers

/--
**The Klarner set has lower density zero.**
It is not the case that the Klarner set has positive lower density
($\liminf_N |A \cap [0, N)|/N > 0$), where the Klarner set is the smallest set of natural numbers
that contains $1$ and is closed under $x \mapsto 2x+1$, $x \mapsto 3x+1$ and $x \mapsto 6x+1$. That
is, its lower density is $0$.

It asserts the negation of the proposition [Erdős Problem 1134 (lower density of the set generated
by 2x + 1, 3x + 1, 6x + 1)](klarner-set-positive-lower-density.md).

Sources:
- T. F. Bloom, Erdős Problems, Problem #1134, https://www.erdosproblems.com/1134 (page read 11
  December 2026, in a stored copy of 28 November 2026; records: "This was answered in the negative
  soon afterwards by Crampin and Hilton (as reported in [Kl82]) [...]").
- J. C. Lagarias, Erdős, Klarner, and the 3x + 1 problem, Amer. Math. Monthly 123 (2016), 753–776.
- D. A. Klarner, A sufficient condition for certain semigroups to be free, J. Algebra (1982),
  140–148 (reporting the result of Crampin and Hilton).
-/
public theorem klarnerSetPositiveLowerDensity_refuted : ¬ klarnerSetPositiveLowerDensity
    := by
  exact not_lt_of_ge lowerDensity_le_zero

end MathlibExt.NumberTheory.KlarnerClosureLowerDensityErdosProblem1134Wanted
