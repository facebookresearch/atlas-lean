/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-!
# Sharp error and erasure thresholds

## Reference

* V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
  August 26, 2025, Definitions 1.3.5–1.3.8, Proposition 1.4.2 and Remark 1.4.3.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding

open Finset

variable {α : Type*} [DecidableEq α] {n : ℕ}

/-- **Detection of symbol errors.** A code detects up to $t$ substitutions if a test accepts
exactly the unchanged transmissions among words differing from the sent word in at most $t$
positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definition 1.3.6; the definition here also permits a zero error
budget. -/
def DetectsErrors (C : Finset (Fin n → α)) (t : ℕ) : Prop :=
  ∃ accept : (Fin n → α) → Bool, ∀ (c : C) y, hammingDist c.val y ≤ t →
    (accept y = true ↔ y = c.val)

/-- **Correction of symbol errors.** A code corrects up to $t$ substitutions if a single decoder
recovers every transmitted codeword from every received word within Hamming distance $t$ of it.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definition 1.3.5; the definition here also permits a zero error
budget. -/
def CorrectsErrors (C : Finset (Fin n → α)) (t : ℕ) : Prop :=
  ∃ decode : (Fin n → α) → C, ∀ (c : C) y, hammingDist c.val y ≤ t → decode y = c

/-- **Correction of erasures.** A code corrects up to $t$ erasures if a single decoder recovers
every transmitted codeword from any observation in which at most $t$ coordinates are marked
missing and all other coordinates are unchanged.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definitions 1.3.7–1.3.8; the definition here also permits a zero
error budget. -/
def CorrectsErasures (C : Finset (Fin n → α)) (t : ℕ) : Prop :=
  ∃ decode : (Fin n → Option α) → C, ∀ (c : C) y,
    #{i | y i = none} ≤ t ∧ (∀ i, y i = none ∨ y i = some (c.val i)) → decode y = c

private theorem decoder_iff {M Y : Type*} [Nonempty M] (R : M → Y → Prop) :
    (∃ f : Y → M, ∀ c y, R c y → f y = c) ↔ ∀ a b y, R a y → R b y → a = b := by
  classical
  constructor
  · rintro ⟨f, hf⟩ a b y ha hb
    exact (hf a y ha).symm.trans (hf b y hb)
  · intro h
    refine ⟨fun y ↦ if hy : ∃ c, R c y then hy.choose else Classical.ofNonempty, ?_⟩
    intro c y hc
    have hy : ∃ c, R c y := ⟨c, hc⟩
    simpa only [dite_eq_left hy] using h hy.choose c y hy.choose_spec hc

private theorem detectsErrors_iff (C : Finset (Fin n → α)) (t : ℕ) :
    DetectsErrors C t ↔ ∀ a b : C, a ≠ b → t < hammingDist a.val b.val := by
  classical
  constructor
  · rintro ⟨accept, h⟩ a b hab
    by_contra! hle
    have hy := (h b b.val (by simp)).2 rfl
    exact hab (Subtype.ext ((h a b.val hle).1 hy).symm)
  · intro h
    refine ⟨fun y ↦ decide (y ∈ C), fun c y hy ↦ ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · intro hmem
      by_contra hne
      exact (h c ⟨y, hmem⟩ (fun he ↦ hne (congrArg Subtype.val he.symm))).not_ge hy
    · rintro rfl
      exact c.property

private theorem correctsErasures_iff (C : Finset (Fin n → α)) [Nonempty C] (t : ℕ) :
    CorrectsErasures C t ↔ ∀ a b : C, a ≠ b → t < hammingDist a.val b.val := by
  rw [CorrectsErasures, decoder_iff]
  constructor
  · intro h a b hab
    by_contra! hle
    let y i := if a.val i = b.val i then some (a.val i) else none
    have hy : #{i | y i = none} ≤ t := by simpa [y, hammingDist] using hle
    apply hab (h a b y ⟨hy, fun i ↦ ?_⟩ ⟨hy, fun i ↦ ?_⟩) <;>
      by_cases he : a.val i = b.val i <;> simp [y, he]
  · rintro h a b y ⟨hy, ha⟩ ⟨_, hb⟩
    by_contra hab
    apply (h a b hab).not_ge (le_trans (card_le_card ?_) hy)
    intro i hi
    apply mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hn := (mem_filter.mp hi).2
    rcases ha i with hh | hh
    · exact hh
    rcases hb i with hh' | hh'
    · exact hh'
    exact (hn (Option.some.inj (hh.symm.trans hh'))).elim

private theorem correctsErrors_iff (C : Finset (Fin n → α)) [Nonempty C] (t : ℕ) :
    CorrectsErrors C t ↔ ∀ a b : C, a ≠ b → 2 * t < hammingDist a.val b.val := by
  rw [CorrectsErrors, decoder_iff]
  constructor
  · intro h a b hab
    by_contra! hle
    let S := univ.filter fun i ↦ a.val i ≠ b.val i
    change S.card ≤ 2 * t at hle
    obtain ⟨U, hU, hcard⟩ := exists_subset_card_eq (s := S) (min_le_right t S.card)
    let y i := if i ∈ U then b.val i else a.val i
    apply hab (h a b y ?_ ?_)
    · apply (card_le_card (t := U) ?_).trans (hcard.le.trans (min_le_left ..))
      intro i hi
      by_contra hnot
      exact (mem_filter.mp hi).2 (by simp [y, hnot])
    · apply (card_le_card (t := S \ U) ?_).trans
      · rw [card_sdiff_of_subset hU, hcard]; omega
      · intro i hi
        have hn := (mem_filter.mp hi).2
        have hu : i ∉ U := fun hu ↦ hn (by simp [y, hu])
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun he ↦ hn (by simp [y, hu, he])⟩, hu⟩
  · intro h a b y ha hb
    by_contra hab
    have hh := hammingDist_triangle_right a.val b.val y
    have := h a b hab
    omega

/-- **Minimum distance and worst-case error correction.** For a block code over a finite alphabet
with minimum Hamming distance $d\ge2$, detection of up to $t$ substitutions and correction
of up to $t$ erasures are each possible exactly when $t\le d-1$. Correction of up to $t$
substitutions is possible exactly when $t\le\lfloor(d-1)/2\rfloor$.
The alphabet is finite as in the source; the proof does not use this.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Proposition 1.4.2 and Remark 1.4.3. -/
theorem error_erasure_thresholds [_hα : Finite α] (C : Finset (Fin n → α)) {d : ℕ} (hd : 2 ≤ d)
    (hmin : IsLeast {k : ℕ | ∃ a b : C, a ≠ b ∧ hammingDist a.val b.val = k} d) (t : ℕ) :
    (DetectsErrors C t ↔ t ≤ d - 1) ∧ (CorrectsErasures C t ↔ t ≤ d - 1) ∧
      (CorrectsErrors C t ↔ t ≤ (d - 1) / 2) := by
  obtain ⟨a, b, hab, hdist⟩ := hmin.1
  let : Nonempty C := ⟨a⟩
  have threshold (s : ℕ) : (∀ x y : C, x ≠ y → s < hammingDist x.val y.val) ↔ s < d :=
    ⟨fun h ↦ hdist ▸ h a b hab, fun hs x y hxy ↦ hs.trans_le (hmin.2 ⟨x, y, hxy, rfl⟩)⟩
  rw [detectsErrors_iff, correctsErasures_iff, correctsErrors_iff, threshold, threshold]
  omega

end MathlibExt.Combinatorics.Coding
