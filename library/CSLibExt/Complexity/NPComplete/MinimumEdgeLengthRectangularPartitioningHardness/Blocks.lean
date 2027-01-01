/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Corners
import CSLibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioningHardness.Contacts

/-!
# Lifting a partition to the dilated figure

Keep one scaled rectangle for each coarse one. Any cut not accounted for by the scaled
cuts must touch a repair pixel, of which there are at most two per coarse cell.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Dilation

open Core

variable {L : ℕ} {P Q : List Cell} {rs : List Rect}

private def blow (L : ℕ) (r : Rect) : Rect :=
  (r.1 * L, r.2.1 * L, r.2.2.1 * L, r.2.2.2 * L)

private def single (p : Cell) : Rect := (p.1, p.2, 1, 1)

private theorem in_blow (hL : 0 < L) {r : Rect} {p : Cell} :
    inRect (blow L r) p ↔ inRect r (coarse L p) := by
  rw [inside_iff, inside_iff]
  simp only [blow, coarse, Nat.le_div_iff_mul_le hL, Nat.div_lt_iff_lt_mul hL, Nat.add_mul]

private theorem in_single {p q : Cell} : inRect (single q) p ↔ p = q := by
  rw [inside_iff, Prod.ext_iff]
  simp only [single]
  omega

private noncomputable def lifted (P Q : List Cell) (L : ℕ) (rs : List Rect) :=
  rs.map (blow L) ++ (extra P.toFinset Q.toFinset L).toList.map single

private theorem lift_part (hL : 0 < L) (hq : Enumerates P.toFinset L Q) (h : IsRectPartition P rs) :
    IsRectPartition Q (lifted P Q L rs) := by
  let E := extra P.toFinset Q.toFinset L
  have aux (r : Rect) (hr : r ∈ rs.map (blow L)) (p) (hp : inRect r p) : Solid P.toFinset L p := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    exact List.mem_toFinset.mpr (h.1 _ hs _ ((in_blow hL).mp hp))
  refine ⟨?_, List.pairwise_append.mpr ⟨?_, ?_, ?_⟩, ?_⟩
  · intro r hr p hp
    rcases List.mem_append.mp hr with hr | hr
    · exact (hq p).mpr (.inl (aux r hr p hp))
    · obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hr
      obtain rfl := in_single.mp hp
      exact List.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hq')).1
  · exact h.2.1.map _ fun _ _ hd p he => hd _ ⟨(in_blow hL).mp he.1, (in_blow hL).mp he.2⟩
  · apply (List.nodup_iff_pairwise_ne.mp E.nodup_toList).map
    intro a b hn p hp
    exact hn ((in_single.mp hp.1).symm.trans (in_single.mp hp.2))
  · intro r hr s hs p hp
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hs
    obtain rfl := in_single.mp hp.2
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hq')).2 (aux _ hr _ hp.1)
  · intro p hp
    by_cases hs : coarse L p ∈ P.toFinset
    · obtain ⟨r, hr, he⟩ := h.2.2 _ (List.mem_toFinset.mp hs)
      exact ⟨blow L r, List.mem_append.mpr (.inl (List.mem_map_of_mem hr)), (in_blow hL).mpr he⟩
    · have he : p ∈ E.toList := Finset.mem_toList.mpr (Finset.mem_filter.mpr
        ⟨List.mem_toFinset.mpr hp, hs⟩)
      exact ⟨single p, List.mem_append.mpr (.inr (List.mem_map_of_mem he)), in_single.mpr rfl⟩

private def base (L : ℕ) (v : Bool) (q : Cell × ℕ) : Cell :=
  if v then (L * q.1.1 + q.2, L * (q.1.2 + 1) - 1)
  else (L * (q.1.1 + 1) - 1, L * q.1.2 + q.2)

private theorem boundary {p : Cell} {v : Bool} (hL : 0 < L)
    (hn : coarse L p ≠ coarse L (step p v)) :
    coarse L (step p v) = step (coarse L p) v ∧
      ∃ i < L, base L v (coarse L p, i) = p := by
  cases v
  · have he := jump (x := p.1) (L := L) (fun h => hn (Prod.ext h rfl))
    refine ⟨Prod.ext he.1 rfl, p.2 % L, Nat.mod_lt _ hL, ?_⟩
    simp [base, coarse, ← he.2, Nat.div_add_mod]
  · have he := jump (x := p.2) (L := L) (fun h => hn (Prod.ext rfl h))
    refine ⟨Prod.ext rfl he.1, p.1 % L, Nat.mod_lt _ hL, ?_⟩
    simp [base, coarse, ← he.2, Nat.div_add_mod]

private theorem cut_cover (hL : 0 < L) (h : IsRectPartition P rs) (Q : List Cell) (v : Bool) :
    cut Q.toFinset (lifted P Q L rs) v ⊆
      ((cut P.toFinset rs v ×ˢ Finset.range L).image (base L v) ∪ extra P.toFinset Q.toFinset L) ∪
        (extra P.toFinset Q.toFinset L).image (fun p => p - step (0, 0) v) := by
  intro p hp
  obtain ⟨h₁, h₂, hn⟩ := mem_cut.mp hp
  by_cases h₃ : coarse L p ∈ P.toFinset
  case neg => exact Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_filter.mpr ⟨h₁, h₃⟩))
  by_cases h₄ : coarse L (step p v) ∈ P.toFinset
  case neg =>
    refine Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨_, Finset.mem_filter.mpr ⟨h₂, h₄⟩, ?_⟩)
    cases v <;> simp [step]
  have separate (r) (hr : r ∈ rs) (he : inRect r (coarse L p))
      (hf : inRect r (coarse L (step p v))) : False :=
    hn (mem_kept.mpr ⟨blow L r, List.mem_append.mpr (.inl (List.mem_map_of_mem hr)),
      (in_blow hL).mpr he, (in_blow hL).mpr hf⟩)
  have ne : coarse L p ≠ coarse L (step p v) := by
    obtain ⟨r, hr, he⟩ := h.2.2 _ (List.mem_toFinset.mp h₃)
    exact fun h => separate _ hr he (h ▸ he)
  obtain ⟨he, i, hi, hi'⟩ := boundary hL ne
  rw [he] at h₄
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨(coarse L p, i), Finset.mem_product.mpr ⟨mem_cut.mpr ⟨h₃, h₄, ?_⟩,
      Finset.mem_range.mpr hi⟩, hi'⟩))
  intro hk
  obtain ⟨r, hr, hx, hy⟩ := mem_kept.mp hk
  exact separate _ hr hx (by rw [he]; exact hy)

private theorem cuts_le (hL : 0 < L) (hq : Enumerates P.toFinset L Q) (h : IsRectPartition P rs)
    (v : Bool) : (cut Q.toFinset (lifted P Q L rs) v).card ≤
      L * (cut P.toFinset rs v).card + 4 * P.toFinset.card := by
  refine (Finset.card_le_card (cut_cover hL h Q v)).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add (Finset.card_union_le _ _) Finset.card_image_le).trans ?_
  refine (Nat.add_le_add (Nat.add_le_add Finset.card_image_le (card_extra hq))
    (card_extra hq)).trans ?_
  rw [Finset.card_product, Finset.card_range, Nat.mul_comm _ L]
  omega

/-- A coarse solution with budget `B` gives a solution of any duplicate-free enumeration
of the corrected figure with positive block side `L`, at cost at most `L * B + 16 * N`
for `N` distinct coarse cells. The coarse enumeration is also required to be duplicate-free. -/
public theorem lift_feasible (hL : 0 < L) (hq : Enumerates P.toFinset L Q) (hp : P.Nodup)
    (hn : Q.Nodup) {B : ℕ} (h : MinimumEdgeLengthRectangularPartitioningFeasible (P, B)) :
    MinimumEdgeLengthRectangularPartitioningFeasible (Q, L * B + 16 * P.toFinset.card) := by
  obtain ⟨rs, hr, he⟩ := h
  change IsRectPartition P rs at hr
  change edgeLength P rs ≤ B at he
  refine ⟨_, lift_part hL hq hr, ?_⟩
  change edgeLength Q (lifted P Q L rs) ≤ L * B + 16 * P.toFinset.card
  rw [length_cuts hn]
  rw [length_cuts hp] at he
  have hb := Nat.mul_le_mul_left L he
  rw [Nat.mul_add] at hb
  have := cuts_le hL hq hr true
  have := cuts_le hL hq hr false
  omega

end MetaMathlibExt.Complexity.NPComplete.MinimumEdgeLengthRectangularPartitioning.Dilation
