/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Exclusivity or two fixed fees for a cost-saving patent -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PatentLicenseSwitch

/-- **Operating profit before any licensing fee.** Two quantity competitors have inverse
price less the initial unit cost equal to $A-b(q_1+q_2)$. Own and rival cost reductions
are $s,t$. At the interior quantity profile the firm's output is $(A+2s-t)/(3b)$,
and its operating profit is $b$ times the square of that output. The patent reduces cost
by $d$ for each licensee; the no-license cost reduction is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, evaluates gains
from an allocation. The operating values used for the licensing comparison are defined here. -/
def earnings (A b s t : ℝ) := (A + 2 * s - t) ^ 2 / (9 * b)

/-- **Patent revenue switches at two thirds of the unlicensed margin.** Assume
$0<d<A$ and $b>0$. In an exclusive sale a loser faces an innovating rival, so the winning
firm's break-even price is its sole-license profit less its profit losing to the rival.
For two nonexclusive licenses the largest common fee supporting both purchases is each
firm's both-license profit less its profit as a nonadopter facing an adopter. This fee
is strictly below the fee at which a unilateral purchase ceases to pay if neither firm
licenses. Strictly between these two fee levels, the only pure equilibria are the asymmetric
purchasing profiles; the displayed best-response inequalities include their endpoint ties. At the
highest sustainable two-license fee, exclusive revenue exceeds dual revenue exactly for
$d>2A/3$, with equality at the boundary. Participation is weak at break-even fees.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 15.3.1, p. 269, concerns value
from allocations. The exclusivity premium and license participation bounds are proved here. -/
theorem switchPoint (A b d : ℝ) (gain : 0 < d) (small : d < A) (slope : 0 < b) :
    let X := earnings A b d 0; let L := earnings A b 0 d; let B := earnings A b d d
    let O := earnings A b 0 0; let E := X - L; let F := B - L; let H := X - O
    let pay := fun (f : ℝ) (own rival : Bool) =>
      earnings A b (if own then d else 0) (if rival then d else 0) - (if own then f else 0)
    let eq := fun f x y => pay f (!x) y ≤ pay f x y ∧ pay f (!y) x ≤ pay f y x
    0 < F ∧ F < H ∧ (∀ f, (eq f true true ↔ f ≤ F) ∧ (eq f false false ↔ H ≤ f) ∧
      (eq f true false ↔ f ∈ Set.Icc F H) ∧ (eq f false true ↔ f ∈ Set.Icc F H)) ∧
      (∀ f, X - f ≥ L ↔ f ≤ E) ∧ E - 2 * F=d * (3 * d - 2 * A) / (9 * b) ∧
      (2 * F < E ↔ 2 * A / 3 < d) ∧ (2 * F=E ↔ d=2 * A / 3) ∧
      (A - d) / (3 * b)>0 := by
  intro X L B O E F H pay eq
  have den : 0 < 9 * b := by linarith
  have ff : F=4 * A * d / (9 * b) := by dsimp [F, B, L, earnings]; ring
  have gap : H - F=4 * d ^ 2 / (9 * b) := by dsimp [H, X, O, F, B, L, earnings]; ring
  have diff : E - 2 * F=d * (3 * d - 2 * A) / (9 * b) := by dsimp [E, F, X, L, B, earnings]; ring
  have pos : 0 < F := by rw [ff]; exact div_pos (mul_pos (by linarith) gain) den
  have positiveGap := div_pos (mul_pos (by norm_num : (0 : ℝ)<4) (sq_pos_of_pos gain)) den
  refine ⟨pos, by linarith only [gap, positiveGap],
    ?_, fun f => by dsimp [E]; constructor <;> intro z <;> linarith, diff, ?_, ?_, ?_⟩
  · intro f; dsimp [eq, pay, F, H, B, L, O, X]; simp only [sub_zero, and_self, Set.mem_Icc]; grind
  · rw [← sub_pos, diff, div_pos_iff_of_pos_right den, mul_pos_iff_of_pos_left gain]
    constructor <;> intro z <;> linarith
  · constructor
    · intro h; have z : d * (3 * d - 2 * A)=0 := by
        have t : d * (3 * d - 2 * A) / (9 * b)=0 := by linarith only [h, diff]
        exact (div_eq_zero_iff.mp t).resolve_right den.ne'
      have u := (mul_eq_zero.mp z).resolve_left gain.ne'; linarith
    · intro z; have u : 3 * d - 2 * A=0 := by linarith only [z]
      rw [u, mul_zero, zero_div] at diff; linarith only [diff]
  · exact div_pos (sub_pos.mpr small) (by linarith)

end MathlibExt.GameTheory.PatentLicenseSwitch
