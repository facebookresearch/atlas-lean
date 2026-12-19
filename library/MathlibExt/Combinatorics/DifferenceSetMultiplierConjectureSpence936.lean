/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.ZMod.Basic

/-!
# A `(936, 375, 150)` difference set refuting the multiplier conjecture

The group `(ℤ/3)² × ℤ/104` has order `936`. Its subset `D` of `375` elements, given by a membership
table, is a `(936, 375, 150)` difference set: every nonzero element is a difference of two elements
of `D` in exactly `150` ways. The order is `n = 375 - 150 = 225 = 3² · 5²`,
and the prime `5` divides
`n` and does not divide `936`, yet `5` is not a multiplier of `D`.

The table was computed from the family Sp of T. Feng, L. Kang, L. Kölsch, B. Schmidt and Q. Xiang,
*Counterexamples to the multiplier conjecture for abelian difference sets*, arXiv:2612.09665v2
(2026), an unrefereed preprint: §5.1, family Sp with `d = 1`, lifted by Theorem 4.1 with `Q = 25`
and `m = 2`; Theorem 2.1 and Table 2, row `(936, 375, 150)`, `p = 5`. Its base is Spence's
`(36, 15, 6)` difference set, Result 5.1(b) of that preprint. This file does not prove that the
table is that construction. It checks the table directly: the statements below are proved by the
kernel, with `decide +kernel`, which the nine-block splitting keeps within memory.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

namespace Spence936

/-- The group `(ℤ/3)² × ℤ/104`, of order `936`. -/
abbrev G : Type := (ZMod 3 × ZMod 3) × ZMod 104

set_option linter.style.longLine false in
/-- The membership table of `D`: bit `(3 a + b) · 104 + c` is set exactly when `((a, b), c) ∈ D`. -/
def mask : ℕ := 11068131971646629300377519728159800763270825710350510305874993468029812664081521095461567692935232785746626114665258701762630839488742207275159745360929842697552152849075498260923082917026179431323325715697092572568834249652475635604447105402023265808448142277139735433576853314665

/-- The index of an element of `G` in the table `mask`. -/
def idx (x : G) : ℕ := (x.1.1.val * 3 + x.1.2.val) * 104 + x.2.val

/-- The table lookup. -/
def inMask (x : G) : Bool := mask.testBit (idx x)

/-- The difference set `D` of `375` elements. -/
def D : Finset G := Finset.univ.filter fun x => inMask x = true

theorem mem_D_iff_inMask (x : G) : x ∈ D ↔ inMask x = true := by
  simp [D]

/-- The bridge from pairs to shifts, as in the `765` module. -/
private lemma diffCount_eq_card_filter (E : Finset G) (g : G) :
    diffCount E g = (E.filter fun a => a - g ∈ E).card := by
  unfold diffCount
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    obtain ⟨⟨ha, hb⟩, h⟩ := hp
    refine ⟨ha, ?_⟩
    have hab : a - g = b := by rw [← h, sub_sub_cancel]
    rw [hab]; exact hb
  · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' (rfl : a = a')
    simp only [Finset.mem_filter, Finset.mem_product] at hp hp'
    have hbb : b = b' := sub_right_injective (hp.2.trans hp'.2.symm)
    rw [hbb]
  · intro a ha
    simp only [Finset.mem_filter] at ha
    refine ⟨(a, a - g), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha.1, ha.2⟩, sub_sub_cancel a g⟩

theorem card_G : Fintype.card G = 936 := by decide +kernel

theorem card_D : D.card = 375 := by
  have : D = Finset.univ.filter fun x => inMask x = true :=
    Finset.ext fun x => by simp [mem_D_iff_inMask]
  rw [this]
  decide +kernel

theorem zmod3_cases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

/-! ### The nine blocks of shifts

The kernel cannot decide the statement for all `936` shifts at once within its memory limit, so the
shifts are split by their `ℤ/3 × ℤ/3` part `(a, b)`. Each block is one `decide +kernel` over the
`104` shifts `((a, b), c)`. -/

theorem block_0_0 : ∀ c : ZMod 104, (((0 : ZMod 3), (0 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((0 : ZMod 3), (0 : ZMod 3)), c)) = true).card = 150 := by
  decide +kernel

theorem block_0_1 : ∀ c : ZMod 104, (((0 : ZMod 3), (1 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((0 : ZMod 3), (1 : ZMod 3)), c)) = true).card = 150 := by
  decide +kernel

theorem block_0_2 : ∀ c : ZMod 104, (((0 : ZMod 3), (2 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((0 : ZMod 3), (2 : ZMod 3)), c)) = true).card = 150 := by
  decide +kernel

theorem block_1_0 : ∀ c : ZMod 104, (((1 : ZMod 3), (0 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((1 : ZMod 3), (0 : ZMod 3)), c)) = true).card = 150 := by
  decide +kernel

theorem block_1_1 : ∀ c : ZMod 104, (((1 : ZMod 3), (1 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((1 : ZMod 3), (1 : ZMod 3)), c)) = true).card = 150 := by
  decide +kernel

theorem block_1_2 : ∀ c : ZMod 104, (((1 : ZMod 3), (2 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((1 : ZMod 3), (2 : ZMod 3)), c)) = true).card = 150 := by
  decide +kernel

theorem block_2_0 : ∀ c : ZMod 104, (((2 : ZMod 3), (0 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((2 : ZMod 3), (0 : ZMod 3)), c)) = true).card = 150 := by
  decide +kernel

theorem block_2_1 : ∀ c : ZMod 104, (((2 : ZMod 3), (1 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((2 : ZMod 3), (1 : ZMod 3)), c)) = true).card = 150 := by
  decide +kernel

theorem block_2_2 : ∀ c : ZMod 104, (((2 : ZMod 3), (2 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((2 : ZMod 3), (2 : ZMod 3)), c)) = true).card = 150 := by
  decide +kernel

/-- **Every nonzero element of `G` is a difference of two elements of `D` in exactly
`150` ways.** -/
theorem diffCount_eq : ∀ g : G, g ≠ 0 → diffCount D g = 150 := by
  rintro ⟨⟨a, b⟩, c⟩ hg
  rw [diffCount_eq_card_filter]
  have hfilt : D.filter (fun x => x - ((a, b), c) ∈ D) =
      Finset.univ.filter fun x : G => inMask x = true ∧ inMask (x - ((a, b), c)) = true :=
    Finset.ext fun x => by simp [mem_D_iff_inMask]
  rw [hfilt]
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · exact block_0_0 c hg
  · exact block_0_1 c hg
  · exact block_0_2 c hg
  · exact block_1_0 c hg
  · exact block_1_1 c hg
  · exact block_1_2 c hg
  · exact block_2_0 c hg
  · exact block_2_1 c hg
  · exact block_2_2 c hg

/-- **`D` is a `(936, 375, 150)` difference set.** -/
theorem isDifferenceSet : IsDifferenceSet D 936 375 150 :=
  ⟨card_G, card_D, diffCount_eq⟩

/-! ### Witnesses that `5` is not a multiplier

For every shift `g` some `d ∈ D` has `5 d - g ∉ D`. As for the shifts, this is checked in nine
blocks `(a, b)`, each over the `104` values of `c`. -/

theorem witness_0_0 : ∀ c : ZMod 104, ∃ d : G, inMask d = true ∧
    inMask (5 • d - (((0 : ZMod 3), (0 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_0_1 : ∀ c : ZMod 104, ∃ d : G, inMask d = true ∧
    inMask (5 • d - (((0 : ZMod 3), (1 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_0_2 : ∀ c : ZMod 104, ∃ d : G, inMask d = true ∧
    inMask (5 • d - (((0 : ZMod 3), (2 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_1_0 : ∀ c : ZMod 104, ∃ d : G, inMask d = true ∧
    inMask (5 • d - (((1 : ZMod 3), (0 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_1_1 : ∀ c : ZMod 104, ∃ d : G, inMask d = true ∧
    inMask (5 • d - (((1 : ZMod 3), (1 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_1_2 : ∀ c : ZMod 104, ∃ d : G, inMask d = true ∧
    inMask (5 • d - (((1 : ZMod 3), (2 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_2_0 : ∀ c : ZMod 104, ∃ d : G, inMask d = true ∧
    inMask (5 • d - (((2 : ZMod 3), (0 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_2_1 : ∀ c : ZMod 104, ∃ d : G, inMask d = true ∧
    inMask (5 • d - (((2 : ZMod 3), (1 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_2_2 : ∀ c : ZMod 104, ∃ d : G, inMask d = true ∧
    inMask (5 • d - (((2 : ZMod 3), (2 : ZMod 3)), c)) = false := by
  decide +kernel

/-- For every shift `g` some element `d` of `D` has `5 d - g ∉ D`. -/
theorem exists_not_mem : ∀ g : G, ∃ d : G, inMask d = true ∧ inMask (5 • d - g) = false := by
  rintro ⟨⟨a, b⟩, c⟩
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl
  · exact witness_0_0 c
  · exact witness_0_1 c
  · exact witness_0_2 c
  · exact witness_1_0 c
  · exact witness_1_1 c
  · exact witness_1_2 c
  · exact witness_2_0 c
  · exact witness_2_1 c
  · exact witness_2_2 c

/-- **The prime `5` is not a multiplier of `D`.** -/
theorem not_isMultiplier_five : ¬ IsMultiplier 5 D := by
  rintro ⟨-, g, h⟩
  obtain ⟨d, hd, hd'⟩ := exists_not_mem g
  have hdD : d ∈ D := (mem_D_iff_inMask d).2 hd
  have h5 : 5 • d ∈ D.image (fun d => 5 • d) := Finset.mem_image_of_mem _ hdD
  rw [h] at h5
  obtain ⟨e, he, hed⟩ := Finset.mem_image.mp h5
  have hsub : 5 • d - g = e := by rw [← hed, add_sub_cancel_right]
  rw [hsub, ← Bool.not_eq_true, ← mem_D_iff_inMask] at hd'
  exact hd' he

/-- **Headline.** There is a `(936, 375, 150)` difference set `D` in `(ℤ/3)² × ℤ/104` for which
`5` is not a multiplier: no translate of `D` equals `5 • D`. This contradicts `MultiplierConjecture` at `ℓ = 5`, since
`5 ∣ 375 - 150 = 225` and `5 ∤ 936`.

Source: T. Feng, L. Kang, L. Kölsch, B. Schmidt and Q. Xiang, *Counterexamples to the multiplier
conjecture for abelian difference sets*, arXiv:2612.09665v2 (2026), §5.1 (family Sp, `d = 1`),
Theorem 4.1 (lift with `Q = 25`, `m = 2`), Theorem 2.1 and Table 2. Unrefereed preprint. -/
theorem exists_isDifferenceSet_936_not_isMultiplier_five :
    ∃ D : Finset G, IsDifferenceSet D 936 375 150 ∧ ¬ IsMultiplier 5 D :=
  ⟨Spence936.D, Spence936.isDifferenceSet, Spence936.not_isMultiplier_five⟩

end Spence936

end MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture
