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
# A `(1800, 1029, 588)` difference set refuting the multiplier conjecture

The group `(ℤ/3)² × ℤ/200` has order `1800`. Its subset `D` of `1029` elements, given by a
membership table, is a `(1800, 1029, 588)` difference set: every nonzero element is a difference of
two elements of `D` in exactly `588` ways. The order is `n = 1029 - 588 = 441 = 3² · 7²`, and the
prime `7` divides `n` and does not divide `1800`, yet `7` is not a multiplier of `D`.

The table is the complemented Spence base of §5.1 of T. Feng, L. Kang, L. Kölsch, B. Schmidt and
Q. Xiang, *Counterexamples to the multiplier conjecture for abelian difference sets*, arXiv:2612.09665v2
(2026) [feng2026multiplier], an unrefereed preprint: the lift of Theorem 4.1 with `Q = 49`, `m = 2`,
`p = 7`, using Result 5.1(b), Eq. (2.2) and Table 2, row `(1800, 1029, 588)`, `p = 7`.

Recipe for the literal table `mask`: take `F_{7⁴} = F_7[x]/(f)` with `f` a primitive quartic, so
that `x` generates the multiplicative group of order `2400`. Let `R` be the set of exponents `e`
with `Tr(x^e) = 1`, where `Tr` is the trace from `F_{7⁴}` to `F_{49}`, `Tr(a) = a + a⁴⁹`; this gives
49 exponents. Reduce them modulo `600`, and identify `ℤ/600` with `ℤ/3 × ℤ/200` by the Chinese
remainder theorem. Let `V = (ℤ/3)²`, `f₁, …, f₄ = (1,0), (0,1), (1,1), (1,2)`, and `H_i = ker f_i`. Put
`B₀ = H₁` and `B_t = V ∖ H_{t+1}` for `t = 1, 2, 3`. Let `w₀, …, w₃ = (1,0), (0,1), (1,0), (1,0)`
(`f_{t+1}(w_t) ≠ 0`, checked in the script). Set `E = ⋃_{t=0}^{3} ⋃_{(σ,a) ∈ R} (B_t + σ·w_t) × {50t + a}`. The bit
`(3a + b)·200 + c` is set exactly when `((a, b), c) ∈ E`. The bits of `mask` were checked against an
independent computation of `E` (1029 bits, equal sets); that computation is not part of this repository. The Lean check below validates the table, not this provenance.

This file does not prove that the table is that construction. It
checks the table directly: the statements below are proved by the kernel, with `decide +kernel`,
split into nine blocks by the `(ℤ/3)²` part.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture

namespace Spence1800

/-- The group `(ℤ/3)² × ℤ/200`, of order `1800`. -/
abbrev G : Type := (ZMod 3 × ZMod 3) × ZMod 200

set_option linter.style.longLine false in
/-- The membership table of `D`: bit `(3 a + b) · 200 + c` is set exactly when `((a, b), c) ∈ D`. -/
def mask : ℕ := 53424131809226211032524012947348341500461541501892262396565904448734501156948998737571624909100220715977562237235453055010993452498840611977505817516074341065430213842845544334015734984597627780300195725625951447102817566892436929240204116951478568282367199454313745099238617861249483020947163385479826323707693717702092825294380333336590121984770110356309466443460680252265391579825317530245057016330752354761548325872628934267186486150151339522747093791850766208087448981679049102946069640687710777106879139655709667782071731573709829750746

/-- The index of an element of `G` in the table `mask`. -/
def idx (x : G) : ℕ := (x.1.1.val * 3 + x.1.2.val) * 200 + x.2.val

/-- The table lookup. -/
def inMask (x : G) : Bool := mask.testBit (idx x)

/-- The difference set `D` of `1029` elements. -/
def D : Finset G := Finset.univ.filter fun x => inMask x = true

theorem mem_D_iff_inMask (x : G) : x ∈ D ↔ inMask x = true := by
  simp [D]

theorem card_G : Fintype.card G = 1800 := by decide +kernel

theorem card_D : D.card = 1029 := by
  have : D = Finset.univ.filter fun x => inMask x = true :=
    Finset.ext fun x => by simp [mem_D_iff_inMask]
  rw [this]
  decide +kernel

theorem zmod3_cases : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide

/-! ### The nine blocks of shifts

The kernel cannot decide the statement for all `1800` shifts at once within its memory limit, so the
shifts are split by their `ℤ/3 × ℤ/3` part `(a, b)`. Each block is one `decide +kernel` over the
`200` shifts `((a, b), c)`. -/

theorem block_0_0 : ∀ c : ZMod 200, (((0 : ZMod 3), (0 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((0 : ZMod 3), (0 : ZMod 3)), c)) = true).card = 588 := by
  decide +kernel

theorem block_0_1 : ∀ c : ZMod 200, (((0 : ZMod 3), (1 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((0 : ZMod 3), (1 : ZMod 3)), c)) = true).card = 588 := by
  decide +kernel

theorem block_0_2 : ∀ c : ZMod 200, (((0 : ZMod 3), (2 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((0 : ZMod 3), (2 : ZMod 3)), c)) = true).card = 588 := by
  decide +kernel

theorem block_1_0 : ∀ c : ZMod 200, (((1 : ZMod 3), (0 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((1 : ZMod 3), (0 : ZMod 3)), c)) = true).card = 588 := by
  decide +kernel

theorem block_1_1 : ∀ c : ZMod 200, (((1 : ZMod 3), (1 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((1 : ZMod 3), (1 : ZMod 3)), c)) = true).card = 588 := by
  decide +kernel

theorem block_1_2 : ∀ c : ZMod 200, (((1 : ZMod 3), (2 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((1 : ZMod 3), (2 : ZMod 3)), c)) = true).card = 588 := by
  decide +kernel

theorem block_2_0 : ∀ c : ZMod 200, (((2 : ZMod 3), (0 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((2 : ZMod 3), (0 : ZMod 3)), c)) = true).card = 588 := by
  decide +kernel

theorem block_2_1 : ∀ c : ZMod 200, (((2 : ZMod 3), (1 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((2 : ZMod 3), (1 : ZMod 3)), c)) = true).card = 588 := by
  decide +kernel

theorem block_2_2 : ∀ c : ZMod 200, (((2 : ZMod 3), (2 : ZMod 3)), c) ≠ 0 →
    (Finset.univ.filter fun x : G => inMask x = true ∧
      inMask (x - (((2 : ZMod 3), (2 : ZMod 3)), c)) = true).card = 588 := by
  decide +kernel

/-- **Every nonzero element of `G` is a difference of two elements of `D` in exactly
`588` ways.** -/
theorem diffCount_eq : ∀ g : G, g ≠ 0 → diffCount D g = 588 := by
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

/-- **`D` is a `(1800, 1029, 588)` difference set.** -/
theorem isDifferenceSet : IsDifferenceSet D 1800 1029 588 :=
  ⟨card_G, card_D, diffCount_eq⟩

/-! ### Witnesses that `7` is not a multiplier

For every shift `g` some `d ∈ D` has `7 • d - g ∉ D`. As for the shifts, this is checked in nine
blocks `(a, b)`, each over the `200` values of `c`. -/

theorem witness_0_0 : ∀ c : ZMod 200, ∃ d : G, inMask d = true ∧
    inMask (7 • d - (((0 : ZMod 3), (0 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_0_1 : ∀ c : ZMod 200, ∃ d : G, inMask d = true ∧
    inMask (7 • d - (((0 : ZMod 3), (1 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_0_2 : ∀ c : ZMod 200, ∃ d : G, inMask d = true ∧
    inMask (7 • d - (((0 : ZMod 3), (2 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_1_0 : ∀ c : ZMod 200, ∃ d : G, inMask d = true ∧
    inMask (7 • d - (((1 : ZMod 3), (0 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_1_1 : ∀ c : ZMod 200, ∃ d : G, inMask d = true ∧
    inMask (7 • d - (((1 : ZMod 3), (1 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_1_2 : ∀ c : ZMod 200, ∃ d : G, inMask d = true ∧
    inMask (7 • d - (((1 : ZMod 3), (2 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_2_0 : ∀ c : ZMod 200, ∃ d : G, inMask d = true ∧
    inMask (7 • d - (((2 : ZMod 3), (0 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_2_1 : ∀ c : ZMod 200, ∃ d : G, inMask d = true ∧
    inMask (7 • d - (((2 : ZMod 3), (1 : ZMod 3)), c)) = false := by
  decide +kernel

theorem witness_2_2 : ∀ c : ZMod 200, ∃ d : G, inMask d = true ∧
    inMask (7 • d - (((2 : ZMod 3), (2 : ZMod 3)), c)) = false := by
  decide +kernel

/-- For every shift `g` some element `d` of `D` has `7 • d - g ∉ D`. -/
theorem exists_not_mem : ∀ g : G, ∃ d : G, inMask d = true ∧ inMask (7 • d - g) = false := by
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

/-- **The prime `7` is not a multiplier of `D`.** -/
theorem not_isMultiplier_seven : ¬ IsMultiplier 7 D := by
  rintro ⟨-, g, h⟩
  obtain ⟨d, hd, hd'⟩ := exists_not_mem g
  have hdD : d ∈ D := (mem_D_iff_inMask d).2 hd
  have h5 : 7 • d ∈ D.image (fun d => 7 • d) := Finset.mem_image_of_mem _ hdD
  rw [h] at h5
  obtain ⟨e, he, hed⟩ := Finset.mem_image.mp h5
  have hsub : 7 • d - g = e := by rw [← hed, add_sub_cancel_right]
  rw [hsub, ← Bool.not_eq_true, ← mem_D_iff_inMask] at hd'
  exact hd' he

/-- **Headline.** There is a `(1800, 1029, 588)` difference set `D` in `(ℤ/3)² × ℤ/200` for which
`7` is not a multiplier: no translate of `D` equals `7 • D`.
This contradicts `MultiplierConjecture` at `ℓ = 7`, since
`7 ∣ 1029 - 588 = 441` and `7 ∤ 1800`.

Source: T. Feng, L. Kang, L. Kölsch, B. Schmidt and Q. Xiang, *Counterexamples to the multiplier
conjecture for abelian difference sets*, arXiv:2612.09665v2 (2026) [feng2026multiplier], §5.1
(complemented Spence base, `d = 1`), Result 5.1(b), Eq. (2.2), Theorem 4.1
(lift with `Q = 49`, `m = 2`),
and Table 2, row `(1800, 1029, 588)`, `p = 7`. Unrefereed preprint. -/
theorem exists_isDifferenceSet_1800_not_isMultiplier_seven :
    ∃ D : Finset G, IsDifferenceSet D 1800 1029 588 ∧ ¬ IsMultiplier 7 D :=
  ⟨Spence1800.D, Spence1800.isDifferenceSet, Spence1800.not_isMultiplier_seven⟩

end Spence1800

end MathlibExt.Combinatorics.DifferenceSetMultiplierConjecture
