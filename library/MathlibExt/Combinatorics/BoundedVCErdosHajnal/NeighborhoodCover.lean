/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BoundedVCErdosHajnal.RelativePacking
import Mathlib.Data.Finset.Max

/-!
# Polynomial covers of a neighborhood family

A maximal separated subfamily supplies representatives. For a symmetric relation, the
neighbors of these representatives refine the clusters into cells on which a single relation
approximates all rows of the adjacency matrix.
-/

namespace MathlibExt.Combinatorics.VCPacking

open Finset

private theorem maximal_separated {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (r : ℝ) :
    ∃ B ⊆ F, (∀ s ∈ B, ∀ t ∈ B, s ≠ t → r < (s \ t).card + (t \ s).card) ∧
      ∀ s ∈ F, s ∉ B → ∃ t ∈ B, (s \ t).card + (t \ s).card ≤ r := by
  classical
  let sep (B : Finset (Finset V)) := ∀ s ∈ B, ∀ t ∈ B, s ≠ t → r < (s \ t).card + (t \ s).card
  let choices := F.powerset.filter sep
  have h₀ : ∅ ∈ choices := by simp [choices, sep]
  obtain ⟨B, hB, hmax⟩ := exists_max_image choices card ⟨∅, h₀⟩
  obtain ⟨hsub, hsep⟩ := mem_filter.mp hB
  refine ⟨B, mem_powerset.mp hsub, hsep, ?_⟩
  intro s hs hnot
  by_contra! hn
  have e : insert s B ∈ choices := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs (mem_powerset.mp hsub)), ?_⟩
    intro a ha b hb hab
    by_cases has : a = s
    · subst a
      exact hn b (mem_of_mem_insert_of_ne hb hab.symm)
    have ha' := mem_of_mem_insert_of_ne ha has
    by_cases hbs : b = s
    · subst b
      simpa only [add_comm] using hn a ha'
    · exact hsep _ ha' _ (mem_of_mem_insert_of_ne hb hbs) hab
  exact (card_lt_card (ssubset_insert hnot)).not_ge (hmax _ e)

/-- A finite set family of VC-dimension at most `d` has a cover by at most
`2(d+1)(8d+1)^d / δ^d` of its own members, where each set differs from its representative on
at most `δ` times the ground-set size and `0 < δ ≤ 1`. -/
public theorem exists_cover {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    {d : ℕ} (hd : F.vcDim ≤ d) {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ B ⊆ F, (B.card : ℝ) ≤ 2 * (d + 1) * (8 * d + 1 : ℝ) ^ d * δ⁻¹ ^ d ∧
      ∀ s ∈ F, ∃ t ∈ B, ((s \ t).card : ℝ) + (t \ s).card ≤ δ * Fintype.card V := by
  obtain ⟨B, hB, hsep, hmax⟩ := maximal_separated F (δ * Fintype.card V)
  refine ⟨B, hB, card_le_of_relative_separation B ((vcDim_mono hB).trans hd) hδ h₁
    (fun s hs t ht hne => (hsep s hs t ht hne).le), ?_⟩
  intro s hs
  by_cases h : s ∈ B
  · exact ⟨s, h, by simpa using mul_nonneg hδ.le (Nat.cast_nonneg (Fintype.card V))⟩
  · exact hmax s hs h

private theorem representatives {V : Type*} [Fintype V] [DecidableEq V] (N : V → Finset V)
    {d : ℕ} (hd : (univ.image N).vcDim ≤ d) {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ (R : Finset V) (c : V → V),
      (R.card : ℝ) ≤ 2 * (d + 1) * (8 * d + 1 : ℝ) ^ d * δ⁻¹ ^ d ∧
      (∀ x, c x ∈ R) ∧ ∀ x, ((N x \ N (c x)).card : ℝ) + (N (c x) \ N x).card ≤
        δ * Fintype.card V := by
  classical
  obtain ⟨B, hB, hsize, hcov⟩ := exists_cover _ hd hδ h₁
  have pick (t : B) : ∃ x, N x = t := by
    obtain ⟨x, _, h⟩ := mem_image.mp (hB t.property)
    exact ⟨x, h⟩
  choose rep hr using pick
  choose f hf he using fun x => hcov (N x) (mem_image_of_mem N (mem_univ x))
  let c (x : V) := rep ⟨f x, hf x⟩
  refine ⟨univ.image rep, c, ?_, fun x => mem_image_of_mem rep (mem_univ _), fun x => ?_⟩
  · have h : (univ.image rep).card ≤ B.card := by simpa using (card_image_le (f := rep) (s := univ))
    exact (Nat.cast_le.mpr h).trans hsize
  · simpa only [c, hr] using he x

/-- A symmetric neighborhood map of VC-dimension at most `d` has a finite vertex labeling on
whose ordered pairs adjacency is constant up to a row error of at most `δ |V|`, for `0 < δ ≤ 1`.
With `m` packing representatives there are at most `m` times the Sauer–Shelah sum on `m` points
labels, and `m` is bounded by the relative packing estimate. The approximating relation need
not be symmetric. -/
public theorem exists_row_model {V : Type*} [Fintype V] [DecidableEq V] (N : V → Finset V)
    (hsym : ∀ x y, x ∈ N y ↔ y ∈ N x) {d : ℕ} (hd : (univ.image N).vcDim ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ (m : ℕ) (label : V → V × Finset V) (adj : V × Finset V → V × Finset V → Prop),
      (m : ℝ) ≤ 2 * (d + 1) * (8 * d + 1 : ℝ) ^ d * δ⁻¹ ^ d ∧
      (univ.image label).card ≤ m * ∑ j ∈ range (d + 1), m.choose j ∧
      ∀ x, ∃ E : Finset V, (E.card : ℝ) ≤ δ * Fintype.card V ∧
        ∀ y ∉ E, y ∈ N x ↔ adj (label x) (label y) := by
  classical
  obtain ⟨R, c, hR, hc, he⟩ := representatives N hd hδ h₁
  let label (v : V) := (c v, R ∩ N v)
  refine ⟨R.card, label, fun u v => u.1 ∈ v.2, hR, ?_, ?_⟩
  · have h : univ.image label ⊆ R ×ˢ traces (univ.image N) R := by
      apply image_subset_iff.mpr
      exact fun v _ => mem_product.mpr ⟨hc v, mem_image_of_mem _ (mem_image_of_mem N (mem_univ v))⟩
    apply (card_le_card h).trans
    rw [card_product]
    exact Nat.mul_le_mul_left _ (card_traces_le _ _ hd)
  · intro x
    refine ⟨(N x \ N (c x)) ∪ (N (c x) \ N x), ?_, ?_⟩
    · exact (Nat.cast_le.mpr (card_union_le ..)).trans (by simpa using he x)
    · intro y hy
      simp only [mem_union, mem_sdiff, not_or] at hy
      simp only [label, mem_inter, hc, true_and, hsym (c x) y]
      tauto

end MathlibExt.Combinatorics.VCPacking
