/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SpecialLinearGrowth.TorusCount

/-!
# Regular elements and their frames

For a regular element, conjugation by a finite symmetric set has fibers
bounded by the number of elements of its square diagonal in the original
frame. In the other direction, for a finite group, fix an element and count
translates of a frame in which it is regular. There are at most `n^n`
orderings of its eigenvalues. Each ordering contributes at most the size of
the subgroup of elements whose images are diagonal in the original frame.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SpecialLinearGrowth

open Matrix Finset
open scoped MatrixGroups Pointwise

variable {E G : Type*} [Field E] [Group G] {n : ℕ}
  (φ : G →* GL (Fin n) E)

local notation "Frame" => GL (Fin n) E

open Classical in
/-- Members of `B` whose images are diagonal in `S`. -/
def diagonals (S : Frame) (B : Finset G) := B.filter fun x => InTorus S (φ x)

open Classical in
/-- Members of `B` whose images are diagonal in `S` with distinct entries. -/
def regulars (S : Frame) (B : Finset G) := B.filter fun x => Regular S (φ x)

variable [DecidableEq G]

/-- If the image of `x` is regular in `S`, count a finite symmetric set
`A` by its conjugates of `x` and the members of `A²` diagonal in `S`. -/
theorem conjugate_bound {A : Finset G} (symm : A⁻¹ = A) {x : G} {S : Frame}
    (reg : Regular S (φ x)) :
    A.card ≤ (A.image (fun a => a * x * a⁻¹)).card * (diagonals φ S (A ^ 2)).card := by
  classical
  let B := A.image fun a => a * x * a⁻¹
  let f (a : A) : B := ⟨_, mem_image_of_mem _ a.property⟩
  suffices h : ∀ s : Finset A, (∀ a ∈ s, ∀ b ∈ s, f a = f b) →
      s.card ≤ (diagonals φ S (A ^ 2)).card by simpa [B] using count_map f h
  intro s same
  rcases s.eq_empty_or_nonempty with emp | ⟨a,ha⟩
  · simp [emp]
  refine card_le_card_of_injOn (fun b : A => a.val⁻¹ * b.val) ?_
    (fun b _ c _ e => Subtype.ext (mul_left_cancel e))
  intro b hb
  refine mem_filter.mpr ⟨?_, ?_⟩
  · rw [sq]
    have ia : a.val⁻¹ ∈ A := by simpa only [symm] using inv_mem_inv a.property
    exact mem_mul.mpr ⟨_, ia, _, b.property, rfl⟩
  rw [map_mul, map_inv]
  apply reg.same_image
  simpa only [f, map_mul, map_inv] using
    congrArg (fun t : B => φ t.val) (same a ha b hb)

variable [Fintype G]

omit [DecidableEq G] in
open Classical in
private theorem fixed_count (S : Frame) (x : G) :
    (univ.filter fun g => Regular (φ g * S) (φ x)).card ≤
      n ^ n * (diagonals φ S univ).card := by
  let D := univ.filter fun g => Regular (φ g * S) (φ x)
  change D.card ≤ _
  rcases D.eq_empty_or_nonempty with emp | ⟨g,hg⟩
  · simp [emp]
  obtain ⟨v, base, _⟩ := (mem_filter.mp hg).2
  choose w hw inj using fun a : D => (mem_filter.mp a.property).2
  choose f hf using fun a => base.reindex (hw a)
  suffices h : ∀ s : Finset D, (∀ a ∈ s, ∀ b ∈ s, f a = f b) →
      s.card ≤ (diagonals φ S univ).card by simpa using count_map f h
  intro s same
  rcases s.eq_empty_or_nonempty with emp | ⟨a,ha⟩
  · simp [emp]
  refine card_le_card_of_injOn (fun b : D => a.val⁻¹ * b.val) ?_
    (fun b _ c _ e => Subtype.ext (mul_left_cancel e))
  intro b hb
  have e : w a = w b := by rw [hf, hf, same a ha b hb]
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [map_mul, map_inv]
  exact (hw a).same_order (e.symm ▸ hw b) (inj a)

omit [DecidableEq G] in
/-- For a finite group represented in dimension `n`, some translate of `S` has
a count of regular elements from `B` which, multiplied by the group order, is
at most `|B| n^n` times the number of group elements whose images are diagonal
in `S`. -/
theorem incidence_bound (S : Frame) (B : Finset G) :
    ∃ g, Fintype.card G * (regulars φ (φ g * S) B).card ≤
      B.card * (n ^ n * (diagonals φ S univ).card) := by
  classical
  let f (g : G) := (regulars φ (φ g * S) B).card
  let h (x : G) := (univ.filter fun g => Regular (φ g * S) (φ x)).card
  obtain ⟨g,_,min⟩ := exists_min_image univ f univ_nonempty
  refine ⟨g, ?_⟩
  calc
    _ ≤ ∑ a, f a := by simpa using card_nsmul_le_sum _ f (f g) min
    _ = ∑ x ∈ B, h x := by simp only [f, regulars, h, card_filter]; exact sum_comm
    _ ≤ _ := sum_le_card_nsmul _ h _ fun x _ => fixed_count φ S x

end MetaMathlibExt.SpecialLinearGrowth
