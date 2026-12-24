/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Three successive minimizers of magnification in an integer sum graph -/

namespace MetaMathlibExt
open Finset
open scoped Pointwise
set_option maxRecDepth 32768
private def A : Finset ℤ :=
  ({0, 1, 5, 6, 9, 16, 20, 31} : Finset ℤ)

private def B : Finset ℤ :=
  ({0, 1, 2, 12} : Finset ℤ)

private def reach (j : ℕ) (X : Finset ℤ) : Finset ℤ :=
  X + j • B

private def opt : Fin 4 → Finset ℤ :=
  ![({ 5, 6, 16 } : Finset ℤ), ({0, 1, 5, 6, 9, 16, 20} : Finset ℤ),
    ({0, 1, 5, 6, 9, 16, 20, 31} : Finset ℤ), ({0, 1, 5, 6, 9, 16, 20, 31} : Finset ℤ)]

private def num : Fin 4 → ℕ :=
  ![8, 34, 51, 63]

private def den : Fin 4 → ℕ :=
  ![3, 7, 8, 8]

private def stepS : Fin 4 → Finset ℤ :=
  ![({0, 1, 2, 12} : Finset ℤ), ({0, 1, 2, 3, 4, 12, 13, 14, 24} : Finset ℤ),
    ({0, 1, 2, 3, 4, 5, 6, 12, 13, 14, 15, 16, 24, 25, 26, 36} : Finset ℤ),
    ({0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 13, 14, 15, 16, 17, 18, 24, 25, 26, 27, 28, 36, 37, 38,
        48} :
      Finset ℤ)]

private theorem atStep (i : Fin 4) : (i.val + 1) • B = stepS i := by revert i; decide +kernel

private def bad (i : Fin 4) (X : Finset ℤ) : Bool :=
  let l := num i * X.card;
  let r := den i * (X + stepS i).card;
  decide (X.Nonempty ∧ (r < l ∨ ¬(r = l ↔ X = opt i)))

private theorem test1 : (A.powerset.filter (fun X ↦ bad 0 X)).card = 0 := by decide +kernel

private theorem test2 : (A.powerset.filter (fun X ↦ bad 1 X)).card = 0 := by decide +kernel

private theorem test3 : (A.powerset.filter (fun X ↦ bad 2 X)).card = 0 := by decide +kernel

private theorem test4 : (A.powerset.filter (fun X ↦ bad 3 X)).card = 0 := by decide +kernel

private theorem valid (i : Fin 4) (X : Finset ℤ) (mem : X ⊆ A) (h : X.Nonempty) :
    num i * X.card ≤ den i * (reach (i.val + 1) X).card ∧
      (num i * X.card = den i * (reach (i.val + 1) X).card ↔ X = opt i) := by
  have z : (A.powerset.filter (fun X ↦ bad i X)).card = 0 := by
    fin_cases i
    · exact test1
    · exact test2
    · exact test3
    · exact test4
  have t := filter_eq_empty_iff.mp (card_eq_zero.mp z) (mem_powerset.mpr mem);
  simp only [bad, decide_eq_true_eq, h, true_and, not_or, not_lt, not_not] at t; unfold reach;
  rw [atStep]; exact ⟨t.1, (eq_comm.trans t.2)⟩

/-- **Three successive minimizers of magnification in an integer sum graph**

Take $A=\{0,1,5,6,9,16,20,31\}$ and $B=\{0,1,2,12\}$ in the integers. From $x$ one step can
reach $x+b$ for any $b\in B$. For a nonempty starting set $X\subseteq A$, the vertices reached
in exactly $j$ steps form $X+jB$. For $j=1,2,3,4$ the least ratios $|X+jB|/|X|$ are
$8/3,34/7,51/8,63/8$, respectively. The minimizers are unique: $\{5,6,16\}$ for one step,
$A\setminus\{31\}$ for two, and $A$ for both three and four. Thus no starting set minimizes
every ratio. If $D_j$ denotes the minimum, the numbers $D_j^{1/j}$ strictly decrease.

Source: Kannan Soundararajan, [Additive Combinatorics: Winter 2007](https://math.stanford.edu/~ksound/Notes.pdf#page=27),
“Plünnecke’s inequalities”, pp. 27–28, the definition of magnification and Example 2.
The four sharp values and their minimizers in this integer graph are derived here. -/
public theorem
  three_successive_minimizers_of_pluennecke_magnification_in_an_integer_sum_graph :
    let A : Finset ℤ := ({0, 1, 5, 6, 9, 16, 20, 31} : Finset ℤ)
    let B : Finset ℤ := ({0, 1, 2, 12} : Finset ℤ)
    let reach (j : ℕ) (X : Finset ℤ) : Finset ℤ := X + j • B
    let opt : Fin 4 → Finset ℤ :=
      ![({ 5, 6, 16 } : Finset ℤ), ({0, 1, 5, 6, 9, 16, 20} : Finset ℤ),
        ({0, 1, 5, 6, 9, 16, 20, 31} : Finset ℤ), ({0, 1, 5, 6, 9, 16, 20, 31} : Finset ℤ)]
    let num : Fin 4 → ℕ := ![8, 34, 51, 63]
    let den : Fin 4 → ℕ := ![3, 7, 8, 8]
    (∀ j : ℕ,
        ∀ X : Finset ℤ,
          ∀ t : ℤ,
            t ∈ reach j X ↔
              ∃ x ∈ X, ∃ f : Fin j → ↥B, x + (List.ofFn (fun i ↦ (f i : ℤ))).sum = t) ∧
      (∀ i : Fin 4,
          (opt i).Nonempty ∧
            opt i ⊆ A ∧ (opt i).card = den i ∧ (reach (i.val + 1) (opt i)).card = num i) ∧
        (∀ i : Fin 4,
            ∀ X : Finset ℤ,
              X ⊆ A →
                X.Nonempty →
                  num i * X.card ≤ den i * (reach (i.val + 1) X).card ∧
                    (num i * X.card = den i * (reach (i.val + 1) X).card ↔ X = opt i)) ∧
          ∀ i : Fin 3,
            (num i.succ) ^ (i.val + 1) * (den i.castSucc) ^ (i.val + 2) <
              (num i.castSucc) ^ (i.val + 2) * (den i.succ) ^ (i.val + 1) := by
  intro A B reach opt num den
  refine ⟨?_, by decide +kernel, valid, by decide +kernel⟩
  intro j X t; change t ∈ X + j • MetaMathlibExt.B ↔ _; rw [Finset.mem_add]; constructor
  · rintro ⟨x, hx, z, hz, rfl⟩; obtain ⟨f, hf⟩ := Finset.mem_nsmul.mp hz;
    exact ⟨x, hx, f, congrArg (x + ·) hf⟩
  · rintro ⟨x, hx, f, rfl⟩; exact ⟨x, hx, _, Finset.mem_nsmul.mpr ⟨f, rfl⟩, rfl⟩

end MetaMathlibExt
