/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Lie.E8TensorSquare.Casimir

/-!
# The positive roots of type `E₈`

The list of the `120` positive roots, its completeness, and sums over the roots as sums over the
list.
-/

@[expose] public section

open Module Set

namespace MathlibExt.Algebra.Lie.E8TensorSquare

/-- The coordinates of the `120` positive roots with respect to the simple roots. -/
def posTuples : List (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [(1, 0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0, 0),
   (0, 0, 0, 1, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0, 0, 0), (0, 0, 0, 0, 0, 1, 0, 0),
   (0, 0, 0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 0, 0, 1), (1, 0, 1, 0, 0, 0, 0, 0),
   (0, 1, 0, 1, 0, 0, 0, 0), (0, 0, 1, 1, 0, 0, 0, 0), (0, 0, 0, 1, 1, 0, 0, 0),
   (0, 0, 0, 0, 1, 1, 0, 0), (0, 0, 0, 0, 0, 1, 1, 0), (0, 0, 0, 0, 0, 0, 1, 1),
   (1, 0, 1, 1, 0, 0, 0, 0), (0, 1, 1, 1, 0, 0, 0, 0), (0, 1, 0, 1, 1, 0, 0, 0),
   (0, 0, 1, 1, 1, 0, 0, 0), (0, 0, 0, 1, 1, 1, 0, 0), (0, 0, 0, 0, 1, 1, 1, 0),
   (0, 0, 0, 0, 0, 1, 1, 1), (1, 1, 1, 1, 0, 0, 0, 0), (1, 0, 1, 1, 1, 0, 0, 0),
   (0, 1, 1, 1, 1, 0, 0, 0), (0, 1, 0, 1, 1, 1, 0, 0), (0, 0, 1, 1, 1, 1, 0, 0),
   (0, 0, 0, 1, 1, 1, 1, 0), (0, 0, 0, 0, 1, 1, 1, 1), (1, 1, 1, 1, 1, 0, 0, 0),
   (1, 0, 1, 1, 1, 1, 0, 0), (0, 1, 1, 2, 1, 0, 0, 0), (0, 1, 1, 1, 1, 1, 0, 0),
   (0, 1, 0, 1, 1, 1, 1, 0), (0, 0, 1, 1, 1, 1, 1, 0), (0, 0, 0, 1, 1, 1, 1, 1),
   (1, 1, 1, 2, 1, 0, 0, 0), (1, 1, 1, 1, 1, 1, 0, 0), (1, 0, 1, 1, 1, 1, 1, 0),
   (0, 1, 1, 2, 1, 1, 0, 0), (0, 1, 1, 1, 1, 1, 1, 0), (0, 1, 0, 1, 1, 1, 1, 1),
   (0, 0, 1, 1, 1, 1, 1, 1), (1, 1, 2, 2, 1, 0, 0, 0), (1, 1, 1, 2, 1, 1, 0, 0),
   (1, 1, 1, 1, 1, 1, 1, 0), (1, 0, 1, 1, 1, 1, 1, 1), (0, 1, 1, 2, 2, 1, 0, 0),
   (0, 1, 1, 2, 1, 1, 1, 0), (0, 1, 1, 1, 1, 1, 1, 1), (1, 1, 2, 2, 1, 1, 0, 0),
   (1, 1, 1, 2, 2, 1, 0, 0), (1, 1, 1, 2, 1, 1, 1, 0), (1, 1, 1, 1, 1, 1, 1, 1),
   (0, 1, 1, 2, 2, 1, 1, 0), (0, 1, 1, 2, 1, 1, 1, 1), (1, 1, 2, 2, 2, 1, 0, 0),
   (1, 1, 2, 2, 1, 1, 1, 0), (1, 1, 1, 2, 2, 1, 1, 0), (1, 1, 1, 2, 1, 1, 1, 1),
   (0, 1, 1, 2, 2, 2, 1, 0), (0, 1, 1, 2, 2, 1, 1, 1), (1, 1, 2, 3, 2, 1, 0, 0),
   (1, 1, 2, 2, 2, 1, 1, 0), (1, 1, 2, 2, 1, 1, 1, 1), (1, 1, 1, 2, 2, 2, 1, 0),
   (1, 1, 1, 2, 2, 1, 1, 1), (0, 1, 1, 2, 2, 2, 1, 1), (1, 2, 2, 3, 2, 1, 0, 0),
   (1, 1, 2, 3, 2, 1, 1, 0), (1, 1, 2, 2, 2, 2, 1, 0), (1, 1, 2, 2, 2, 1, 1, 1),
   (1, 1, 1, 2, 2, 2, 1, 1), (0, 1, 1, 2, 2, 2, 2, 1), (1, 2, 2, 3, 2, 1, 1, 0),
   (1, 1, 2, 3, 2, 2, 1, 0), (1, 1, 2, 3, 2, 1, 1, 1), (1, 1, 2, 2, 2, 2, 1, 1),
   (1, 1, 1, 2, 2, 2, 2, 1), (1, 2, 2, 3, 2, 2, 1, 0), (1, 2, 2, 3, 2, 1, 1, 1),
   (1, 1, 2, 3, 3, 2, 1, 0), (1, 1, 2, 3, 2, 2, 1, 1), (1, 1, 2, 2, 2, 2, 2, 1),
   (1, 2, 2, 3, 3, 2, 1, 0), (1, 2, 2, 3, 2, 2, 1, 1), (1, 1, 2, 3, 3, 2, 1, 1),
   (1, 1, 2, 3, 2, 2, 2, 1), (1, 2, 2, 4, 3, 2, 1, 0), (1, 2, 2, 3, 3, 2, 1, 1),
   (1, 2, 2, 3, 2, 2, 2, 1), (1, 1, 2, 3, 3, 2, 2, 1), (1, 2, 3, 4, 3, 2, 1, 0),
   (1, 2, 2, 4, 3, 2, 1, 1), (1, 2, 2, 3, 3, 2, 2, 1), (1, 1, 2, 3, 3, 3, 2, 1),
   (2, 2, 3, 4, 3, 2, 1, 0), (1, 2, 3, 4, 3, 2, 1, 1), (1, 2, 2, 4, 3, 2, 2, 1),
   (1, 2, 2, 3, 3, 3, 2, 1), (2, 2, 3, 4, 3, 2, 1, 1), (1, 2, 3, 4, 3, 2, 2, 1),
   (1, 2, 2, 4, 3, 3, 2, 1), (2, 2, 3, 4, 3, 2, 2, 1), (1, 2, 3, 4, 3, 3, 2, 1),
   (1, 2, 2, 4, 4, 3, 2, 1), (2, 2, 3, 4, 3, 3, 2, 1), (1, 2, 3, 4, 4, 3, 2, 1),
   (2, 2, 3, 4, 4, 3, 2, 1), (1, 2, 3, 5, 4, 3, 2, 1), (2, 2, 3, 5, 4, 3, 2, 1),
   (1, 3, 3, 5, 4, 3, 2, 1), (2, 3, 3, 5, 4, 3, 2, 1), (2, 2, 4, 5, 4, 3, 2, 1),
   (2, 3, 4, 5, 4, 3, 2, 1), (2, 3, 4, 6, 4, 3, 2, 1), (2, 3, 4, 6, 5, 3, 2, 1),
   (2, 3, 4, 6, 5, 4, 2, 1), (2, 3, 4, 6, 5, 4, 3, 1), (2, 3, 4, 6, 5, 4, 3, 2)]

/-- The lattice vector with the given eight coordinates. -/
def ofTuple : ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ → Q
  | (a0, a1, a2, a3, a4, a5, a6, a7) => ![a0, a1, a2, a3, a4, a5, a6, a7]

/-- The list of the positive roots. -/
def posList : List Q := posTuples.map ofTuple

set_option maxRecDepth 100000 in
private theorem posList_closed : ∀ a ∈ posList, ∀ i, ip (al i) a = -1 → al i + a ∈ posList := by
  decide +kernel

private theorem posList_al : ∀ i, al i ∈ posList := by decide +kernel

/-- The entries of `posList` are roots with nonnegative coordinates. -/
theorem posList_isRoot : ∀ a ∈ posList, IsRoot a ∧ ∀ j, 0 ≤ a j := by decide +kernel

private theorem posList_nodup : posList.Nodup := by decide +kernel

private theorem mem_posList {a : Q} (ha : IsRoot a) (hpos : ∀ j, 0 ≤ a j) : a ∈ posList := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ht a = n := ⟨(ht a).toNat, by
    have : 0 ≤ ht a := Finset.sum_nonneg fun j _ => hpos j
    omega⟩
  induction n using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    obtain ⟨i, rfl | ⟨h1, h2, h3⟩⟩ := pos_root_step ha hpos
    · exact posList_al i
    · have h4 : ht (a - al i) = n - 1 := by
        rw [← hn]; simp [ht, al, Finset.sum_sub_distrib]
      have h5 : 0 ≤ ht (a - al i) := Finset.sum_nonneg fun j _ => h2 j
      have := posList_closed _ (ih (n - 1) (by omega) h1 h2 (by omega)) i h3
      rwa [add_sub_cancel] at this

/-- A sum over the roots is the sum over `posList` of the values at each root and its negative. -/
theorem sum_root {N : Type*} [AddCommMonoid N] (φ : Q → N) :
    ∑ a : Root, φ a.1 = (posList.map fun a => φ a + φ (-a)).sum := by
  classical
  have h1 : (Finset.univ : Finset Root).image Subtype.val =
      posList.toFinset ∪ posList.toFinset.image (fun a => -a) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨⟨a, ha⟩, rfl⟩
      rcases root_pos_or_neg ha with h | h
      · exact Or.inl (mem_posList ha h)
      · exact Or.inr ⟨-a, mem_posList ha.neg h, neg_neg a⟩
    · rintro (h | ⟨b, hb, rfl⟩)
      · exact ⟨⟨a, (posList_isRoot a h).1⟩, rfl⟩
      · exact ⟨⟨-b, (posList_isRoot b hb).1.neg⟩, rfl⟩
  have h2 : Disjoint posList.toFinset (posList.toFinset.image (fun a => -a)) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image, List.mem_toFinset] at ha hb
    obtain ⟨b, hb, rfl⟩ := hb
    have h3 := posList_isRoot _ ha
    have h4 := posList_isRoot _ hb
    refine h4.1.ne_zero (funext fun j => ?_)
    have h5 := h3.2 j
    have h6 := h4.2 j
    simp only [Pi.neg_apply, Pi.zero_apply] at *
    omega
  rw [← Finset.sum_image (f := φ) (g := Subtype.val) (fun x _ y _ h => Subtype.ext h), h1,
    Finset.sum_union h2, Finset.sum_image (fun x _ y _ h => neg_injective h),
    List.sum_toFinset _ posList_nodup, List.sum_toFinset _ posList_nodup, ← List.sum_map_add]

end MathlibExt.Algebra.Lie.E8TensorSquare
