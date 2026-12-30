/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Lattice.HypercubicLattice
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Sets of sites of the square lattice with the most adjacent pairs

A set of `m * m` sites has at most `2 * m * m - 2 * m` adjacent pairs, and only a square of side
`m` has that many.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HPFolding.LatticeSets

open StatMech.Lattice

/- The site one step to the right. -/
def right (x : Site 2) : Site 2 := ![x 0 + 1, x 1]

/- The site one step up. -/
def up (x : Site 2) : Site 2 := ![x 0, x 1 + 1]

/- The number of horizontal adjacent pairs of `S`. -/
def hEdges (S : Finset (Site 2)) : ℕ := (S.filter fun x => right x ∈ S).card

/- The number of vertical adjacent pairs of `S`. -/
def vEdges (S : Finset (Site 2)) : ℕ := (S.filter fun x => up x ∈ S).card

/- The rows met by `S`. -/
def rows (S : Finset (Site 2)) : Finset ℤ := S.image fun x => x 1

/- The columns met by `S`. -/
def cols (S : Finset (Site 2)) : Finset ℤ := S.image fun x => x 0

/- The square of side `m` with lowest corner `(a, b)`. -/
def square (a b : ℤ) (m : ℕ) : Finset (Site 2) :=
  (Finset.Ico a (a + m) ×ˢ Finset.Ico b (b + m)).image fun p => ![p.1, p.2]

private theorem site_eq (x : Site 2) : ![x 0, x 1] = x := by
  funext k; fin_cases k <;> rfl

private theorem mk_injective : Function.Injective fun p : ℤ × ℤ => (![p.1, p.2] : Site 2) := by
  intro p q h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact Prod.ext h0 h1

/- Each row has a rightmost site, which has no site to its right. -/
private theorem rows_subset (S : Finset (Site 2)) :
    rows S ⊆ (S.filter fun x => right x ∉ S).image fun x => x 1 := by
  intro y hy
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (S.filter fun x => x 1 = x₀ 1) (fun x => x 0)
    ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
  obtain ⟨hxS, hxy⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, fun hr => ?_⟩, hxy⟩
  have := hmax (right x) (Finset.mem_filter.mpr ⟨hr, by simpa [right] using hxy⟩)
  simp only [right, Matrix.cons_val_zero] at this
  omega

/- Each column has a top site, which has no site above it. -/
private theorem cols_subset (S : Finset (Site 2)) :
    cols S ⊆ (S.filter fun x => up x ∉ S).image fun x => x 0 := by
  intro y hy
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (S.filter fun x => x 0 = x₀ 0) (fun x => x 1)
    ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, rfl⟩⟩
  obtain ⟨hxS, hxy⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, fun hr => ?_⟩, hxy⟩
  have := hmax (up x) (Finset.mem_filter.mpr ⟨hr, by simpa [up] using hxy⟩)
  simp only [up, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
  omega

theorem hEdges_add_card_rows_le (S : Finset (Site 2)) : hEdges S + (rows S).card ≤ S.card := by
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => right x ∈ S)
  have h' := (Finset.card_le_card (rows_subset S)).trans Finset.card_image_le
  unfold hEdges
  convert Nat.add_le_add_left h' _ using 1
  rw [h]

theorem vEdges_add_card_cols_le (S : Finset (Site 2)) : vEdges S + (cols S).card ≤ S.card := by
  have h := Finset.card_filter_add_card_filter_not (s := S) (fun x => up x ∈ S)
  have h' := (Finset.card_le_card (cols_subset S)).trans Finset.card_image_le
  unfold vEdges
  convert Nat.add_le_add_left h' _ using 1
  rw [h]

private theorem subset_image_prod (S : Finset (Site 2)) :
    S ⊆ (cols S ×ˢ rows S).image fun p => ![p.1, p.2] := by
  intro x hx
  refine Finset.mem_image.mpr ⟨(x 0, x 1), ?_, site_eq x⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_image_of_mem _ hx⟩

theorem card_le_cols_mul_rows (S : Finset (Site 2)) :
    S.card ≤ (cols S).card * (rows S).card := by
  rw [← Finset.card_product]
  exact (Finset.card_le_card (subset_image_prod S)).trans Finset.card_image_le

theorem edges_add_le (S : Finset (Site 2)) (m : ℕ) (h : S.card = m * m) :
    hEdges S + vEdges S + 2 * m ≤ 2 * (m * m) := by
  have h₁ := hEdges_add_card_rows_le S
  have h₂ := vEdges_add_card_cols_le S
  have h₃ := card_le_cols_mul_rows S
  nlinarith [sq_nonneg ((cols S).card - (rows S).card : ℤ)]

/- A finite set of integers closed under successor below its maximum is an interval. -/
private theorem eq_Ico_of_succ {X : Finset ℤ} {m : ℕ} (hm : X.card = m) (hX : X.Nonempty)
    (h : ∀ x ∈ X, x ≠ X.max' hX → x + 1 ∈ X) : X = Finset.Ico (X.min' hX) (X.min' hX + m) := by
  set a := X.min' hX
  set b := X.max' hX
  have hk : ∀ k : ℕ, a + k ≤ b → a + k ∈ X := by
    intro k
    induction k with
    | zero => intro _; simpa using X.min'_mem hX
    | succ k ih =>
      intro hk
      have := h (a + k) (ih (by omega)) (by omega)
      simpa [Nat.cast_succ, add_assoc] using this
  have hsub : Finset.Icc a b ⊆ X := by
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_Icc.mp hz
    have := hk (z - a).toNat (by omega)
    rwa [show a + ((z - a).toNat : ℤ) = z by omega] at this
  have heq : X = Finset.Icc a b :=
    (Finset.eq_of_subset_of_card_le hsub (Finset.card_le_card fun z hz =>
      Finset.mem_Icc.mpr ⟨X.min'_le z hz, X.le_max' z hz⟩)).symm
  have hc : (Finset.Icc a b).card = m := by rw [← heq]; exact hm
  rw [Int.card_Icc] at hc
  rw [heq]
  ext z
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  omega

theorem eq_square (S : Finset (Site 2)) (m : ℕ) (h : S.card = m * m)
    (hE : 2 * (m * m) ≤ hEdges S + vEdges S + 2 * m) : ∃ a b : ℤ, S = square a b m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, 0, ?_⟩
    have h0 : S = ∅ := Finset.card_eq_zero.mp (by simpa using h)
    subst h0
    simp [square]
  have h₁ := hEdges_add_card_rows_le S
  have h₂ := vEdges_add_card_cols_le S
  have h₃ := card_le_cols_mul_rows S
  have hsum : (rows S).card + (cols S).card ≤ 2 * m := by omega
  have hcr : (cols S).card = (rows S).card := by
    nlinarith [sq_nonneg ((cols S).card - (rows S).card : ℤ)]
  have hr : (rows S).card = m := by
    rw [hcr] at h₃
    refine le_antisymm (by omega) ?_
    nlinarith
  have hc : (cols S).card = m := hcr.trans hr
  have hh : hEdges S + m = S.card := by omega
  have hv : vEdges S + m = S.card := by omega
  have hS : S = (cols S ×ˢ rows S).image fun p => ![p.1, p.2] :=
    Finset.eq_of_subset_of_card_le (subset_image_prod S) (by
      rw [Finset.card_image_of_injective _ mk_injective, Finset.card_product, h, hr, hc])
  have hmem : ∀ x ∈ cols S, ∀ y ∈ rows S, (![x, y] : Site 2) ∈ S := by
    intro x hx y hy
    rw [hS]
    exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩
  have hrowEnd : ∀ p ∈ S, ∀ q ∈ S, right p ∉ S → right q ∉ S → p 1 = q 1 → p = q := by
    have hcard : (S.filter fun x => right x ∉ S).card = m := by
      have := Finset.card_filter_add_card_filter_not (s := S) (fun x => right x ∈ S)
      unfold hEdges at hh
      omega
    have himg : ((S.filter fun x => right x ∉ S).image fun x => x 1).card =
        (S.filter fun x => right x ∉ S).card := by
      apply le_antisymm Finset.card_image_le
      rw [hcard, ← hr]
      exact Finset.card_le_card (rows_subset S)
    intro p hp q hq hp' hq' hpq
    exact Finset.card_image_iff.mp himg (Finset.mem_filter.mpr ⟨hp, hp'⟩)
      (Finset.mem_filter.mpr ⟨hq, hq'⟩) hpq
  have hcolEnd : ∀ p ∈ S, ∀ q ∈ S, up p ∉ S → up q ∉ S → p 0 = q 0 → p = q := by
    have hcard : (S.filter fun x => up x ∉ S).card = m := by
      have := Finset.card_filter_add_card_filter_not (s := S) (fun x => up x ∈ S)
      unfold vEdges at hv
      omega
    have himg : ((S.filter fun x => up x ∉ S).image fun x => x 0).card =
        (S.filter fun x => up x ∉ S).card := by
      apply le_antisymm Finset.card_image_le
      rw [hcard, ← hc]
      exact Finset.card_le_card (cols_subset S)
    intro p hp q hq hp' hq' hpq
    exact Finset.card_image_iff.mp himg (Finset.mem_filter.mpr ⟨hp, hp'⟩)
      (Finset.mem_filter.mpr ⟨hq, hq'⟩) hpq
  have hcne : (cols S).Nonempty := Finset.card_pos.mp (by omega)
  have hrne : (rows S).Nonempty := Finset.card_pos.mp (by omega)
  have hcolsucc : ∀ x ∈ cols S, x ≠ (cols S).max' hcne → x + 1 ∈ cols S := by
    intro x hx hne
    by_contra hx1
    obtain ⟨y, hy⟩ := hrne
    have hM := (cols S).max'_mem hcne
    have hp := hmem x hx y hy
    have hq := hmem _ hM y hy
    have hp' : right ![x, y] ∉ S := fun h' =>
      hx1 (Finset.mem_image.mpr ⟨_, h', by simp [right]⟩)
    have hq' : right ![(cols S).max' hcne, y] ∉ S := fun h' => by
      have := (cols S).le_max' ((cols S).max' hcne + 1)
        (Finset.mem_image.mpr ⟨_, h', by simp [right]⟩)
      omega
    have := congrFun (hrowEnd _ hp _ hq hp' hq' (by simp)) 0
    exact hne (by simpa using this)
  have hrowsucc : ∀ y ∈ rows S, y ≠ (rows S).max' hrne → y + 1 ∈ rows S := by
    intro y hy hne
    by_contra hy1
    obtain ⟨x, hx⟩ := hcne
    have hM := (rows S).max'_mem hrne
    have hp := hmem x hx y hy
    have hq := hmem x hx _ hM
    have hp' : up ![x, y] ∉ S := fun h' =>
      hy1 (Finset.mem_image.mpr ⟨_, h', by simp [up]⟩)
    have hq' : up ![x, (rows S).max' hrne] ∉ S := fun h' => by
      have := (rows S).le_max' ((rows S).max' hrne + 1)
        (Finset.mem_image.mpr ⟨_, h', by simp [up]⟩)
      omega
    have := congrFun (hcolEnd _ hp _ hq hp' hq' (by simp)) 1
    exact hne (by simpa using this)
  have hcI := eq_Ico_of_succ hc hcne hcolsucc
  have hrI := eq_Ico_of_succ hr hrne hrowsucc
  refine ⟨(cols S).min' hcne, (rows S).min' hrne, ?_⟩
  rw [square, ← hcI, ← hrI]
  exact hS

end MetaMathlibExt.Complexity.NPComplete.HPFolding.LatticeSets
