/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.DisperserRectangles
public import MathlibExt.Probability.MarkovMixing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Dispersion without extraction and an exact coverage boundary

The first diagnostic distinguishes support from statistical distance. In the second, two
rows share a two-vertex neighborhood, while either of them paired with the remaining row
covers the four-vertex right side.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace DisperserRectanglesTest

open Finset MathlibExt.InformationTheory.DisperserRectangles MathlibExt.Probability.MarkovMixing

/-- **Full Boolean support need not be close to uniform.** One left vertex has eight labels.
Only label zero goes to true. Under the point-mass input (the unique probability law), both
outputs are present, but the TV distance from the fair Boolean law is $3/8$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Definition 6.19 and Proposition 6.20, p. 182, concern coverage. This eight-label example
is supplied here: both bits are reached but the distance to uniform is 3/8. -/
theorem biased : let f := fun (_ : Unit) (d : Fin 8) ↦ decide (d = 0)
    let q := output f (fun _ ↦ 1)
    positive q = univ ∧ q true = 1/8 ∧ q false = 7/8 ∧ tvDist q (fun _ ↦ 1/2) = 3/8 := by
  intro f q
  have ht : q true = 1/8 := by norm_num [q, output, f, Fin.sum_univ_succ]
  have hf : q false = 7/8 := by norm_num [q, output, f, Fin.sum_univ_succ]
  refine ⟨?_, ht, hf, ?_⟩
  · ext b; cases b <;> norm_num [positive, ht, hf]
  · norm_num [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_bool, ht, hf]

/-- **Exact dispersion tolerance with three rows.** For $K=2$, the first two rows both reach
only outputs zero and one, while the third reaches two and three. For all normalized sources
capped at $1/2$, coverage at tolerance $\varepsilon$ holds exactly when $\varepsilon\ge1/2$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.2.2, Proposition 6.20, p. 182, requires at least (1−ε)M outputs. This three-row test computes
the exact boundary ε≥1/2 for K=2, including equality. -/
theorem threshold (ε : ℝ) :
    let f := fun (x : Fin 3) (d : Bool) ↦ if x = 2 then (if d then (3 : Fin 4) else 2)
      else (if d then 1 else 0)
    (∀ p, Source 2 p → (1-ε)*4 ≤ ((positive (output f p)).card : ℝ)) ↔ 1/2 ≤ ε := by
  intro f; rw [support_iff f (by decide)]
  have hsmall : (neighbors f ({0,1} : Finset (Fin 3))).card = 2 := by dsimp [f]; decide +kernel
  have hall : ∀ S : Finset (Fin 3), S.card = 2 → 2 ≤ (neighbors f S).card := by
    dsimp [f]; decide +kernel
  constructor
  · intro h; specialize h {0,1} (by decide); rw [hsmall] at h; norm_num at h; linarith
  · intro h S hs
    have hh : (2 : ℝ) ≤ (neighbors f S).card := by exact_mod_cast hall S hs
    linarith

end DisperserRectanglesTest
