/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Mixed unique-neighbor deletion scans

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan asks about neighbors incident only once to a left set. The
two-site intervention and its two-weight separation of support masses are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PairDeletionUniqueNeighborSpectra
open Finset

/-- **Unique-neighbor meter after masking two possible left vertices.** Each right
vertex supplies its original support size, the incidences with the two named left
vertices, and a real weight. Omitting an incident vertex reduces the degree by one.
The setting $t$ weights a support by $t$ raised to its original, not surviving, size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan singles out neighbors hit by exactly one edge. This
weighted two-deletion meter is defined here. -/
def meter {I : Type*} [Fintype I] (d : I → ℕ) (l r : I → Bool) (w : I → ℝ)
    (t : ℝ) (x y : Bool) := ∑ i,if d i=1+(if x && l i then 1 else 0)+(if y && r i then 1 else 0)
      then w i*t^(d i) else 0

/-- **Two differently weighted deletion contrasts separate the pair and triple terms.**
Compare two weightings of a fixed finite support system. If both named vertices are
incident, assume the original support has size at least two (distinct vertices).
At two distinct nonzero real settings read only the mixed difference of the four
meters. Agreement is exactly equality of the two total incident masses of degrees
two and three; all higher-order supports and supports missing either vertex are
unrestricted. Individual right-vertex weights need not be identified.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan defines unique neighbors of a chosen left set. The
two-setting recovery of shared degree-two and degree-three masses is derived here. -/
theorem identify {I : Type*} [Fintype I] (d : I → ℕ) (l r : I → Bool) (p q : I → ℝ)
    (realizable : ∀ i, l i = true → r i = true → 2 ≤ d i) (s t : ℝ) (live : s * t * (s - t) ≠ 0) :
    let H := fun (w : I → ℝ) (k : ℕ) ↦ ∑ i,if l i && r i && decide (d i=k) then w i else 0
    let mix := fun w u ↦ meter d l r w u true true-meter d l r w u true false-
      meter d l r w u false true+meter d l r w u false false
    (mix p s=mix q s ∧ mix p t=mix q t) ↔ H p 2=H q 2 ∧ H p 3=H q 3 := by
  intro H mix
  have expr (w : I → ℝ) (u : ℝ) : mix w u= -2*u^2*H w 2+u^3*H w 3 := by
    dsimp only [mix,H,meter]; simp only [←sum_sub_distrib,←sum_add_distrib,mul_sum]
    apply sum_congr rfl; intro i _
    by_cases a : l i=true <;> by_cases b : r i=true
    all_goals have h := realizable i
    all_goals by_cases h1 : d i=1 <;> by_cases h2 : d i=2 <;> by_cases h3 : d i=3 <;>
      simp_all <;> ring
  rw [expr,expr,expr,expr]; constructor
  · rintro ⟨a,b⟩
    have ps : s≠0 ∧ t≠0 ∧ s-t≠0 := by simpa [mul_ne_zero_iff,and_assoc] using live
    have u : -2*H p 2+s*H p 3= -2*H q 2+s*H q 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ps.1); linear_combination a
    have v : -2*H p 2+t*H p 3= -2*H q 2+t*H q 3 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 ps.2.1); linear_combination b
    have c : H p 3=H q 3 := by apply mul_left_cancel₀ ps.2.2; linear_combination u-v
    exact ⟨by rw [c] at v; linarith,c⟩
  · rintro ⟨a,b⟩; rw [a,b]; exact ⟨rfl,rfl⟩

end MathlibExt.Combinatorics.PairDeletionUniqueNeighborSpectra
