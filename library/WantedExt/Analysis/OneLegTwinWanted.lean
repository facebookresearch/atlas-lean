/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.LinearMultistep

/-!
# One-leg twin of a linear multistep method
-/

@[expose] public section

namespace MathlibExt.Analysis.Numerical

open scoped BigOperators

/-- The one-leg step relation for the autonomous equation `y' = f(y)`, with
normalizing weight sum `s = ∑ j, β j`. Writing `A = ∑ j, α j * y (n + j)` and
`B = ∑ j, β j * y (n + j)`, the window `y n, …, y (n + k)` is a step exactly when
`A = h * s * f (B / s)`. It evaluates `f` once, at the weighted mean `B / s` of the samples. -/
def IsOneLegStep (k : ℕ) (α β : Fin (k + 1) → ℝ) (f : ℝ → ℝ) (h : ℝ)
    (y : ℕ → ℝ) (n : ℕ) : Prop :=
  (∑ j, α j * y (n + j.val)) =
    h * (∑ j, β j) * f ((∑ j, β j * y (n + j.val)) / (∑ j, β j))

/-- For admissible coefficients of a linear `k`-step method (`0 < k`, `α k ≠ 0`, and `α 0 ≠ 0`
or `β 0 ≠ 0`), with `σ` the method's second characteristic polynomial, `IsOneLegStep` holds
exactly when `∑ j, α j * y (n + j) = h * σ(1) * f ((∑ j, β j * y (n + j)) / σ(1))`. -/
theorem isOneLegStep_iff (k : ℕ) (hk : 0 < k) (α β : Fin (k + 1) → ℝ)
    (hα : α (Fin.last k) ≠ 0) (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0)
    (f : ℝ → ℝ) (h : ℝ) (y : ℕ → ℝ) (n : ℕ) :
    IsOneLegStep k α β f h y n ↔
      (∑ j, α j * y (n + j.val)) =
        h * (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 *
          f ((∑ j, β j * y (n + j.val)) /
            (linearMultistepMethod k hk α β hα h₀).sigma.eval 1) := by
  rw [LinearMultistepData.sigma_eval_one]
  rfl

/-- **One-leg twin of a linear multistep method.** For admissible coefficients of a
linear `k`-step method and `s = σ(1) ≠ 0`, dividing both coefficient lists by `s`
preserves admissibility and makes the right-hand weight sum `1`. The one-leg step is
`∑ α_j y_{n+j} = h s f((∑ β_j y_{n+j}) / s)`, equivalently the normalized equation
`∑ (α_j / s) y_{n+j} = h f(∑ (β_j / s) y_{n+j})`. It contains a single evaluation
point for `f`. For `s = 1` the divisions and the factor `s` disappear.

Simultaneous multiplication of both coefficient lists by any nonzero real number
preserves the step relation. Trapezium with coefficients `(-1, 1)`, `(1/2, 1/2)`,
and its scaled presentation `(-2, 2)`, `(1, 1)`, both give implicit midpoint.
No positivity of `s` or the weights, regularity of `f`, or implicit solvability is assumed.

See E. Süli, *Numerical Solution of Ordinary Differential Equations*, Oxford lecture notes,
2 March 2022, §5, (95)–(96) and the trapezium example,
<https://people.maths.ox.ac.uk/suli/nsodes.pdf>; E. Hairer and G. Wanner,
*Solving Ordinary Differential Equations II*, 2nd edition, Springer, 1996,
§V.6, (6.5)–(6.6), <https://doi.org/10.1007/978-3-642-05221-7>. -/
theorem_wanted oneLegTwin_normalization_and_scaling
    (k : ℕ) (hk : 0 < k) (α β : Fin (k + 1) → ℝ)
    (hα : α (Fin.last k) ≠ 0) (h₀ : α 0 ≠ 0 ∨ β 0 ≠ 0)
    (hs : (linearMultistepMethod k hk α β hα h₀).sigma.eval 1 ≠ 0) :
    let s := (linearMultistepMethod k hk α β hα h₀).sigma.eval 1
    (∑ j, β j / s) = 1 ∧
    α (Fin.last k) / s ≠ 0 ∧ (α 0 / s ≠ 0 ∨ β 0 / s ≠ 0) ∧
    ∀ (f : ℝ → ℝ) (h : ℝ) (y : ℕ → ℝ) (n : ℕ),
      (IsOneLegStep k α β f h y n ↔
        (∑ j, (α j / s) * y (n + j.val)) =
          h * f (∑ j, (β j / s) * y (n + j.val))) ∧
      (IsOneLegStep k (fun j => α j / s) (fun j => β j / s) f h y n ↔
        IsOneLegStep k α β f h y n) ∧
      (s = 1 → (IsOneLegStep k α β f h y n ↔
        (∑ j, α j * y (n + j.val)) = h * f (∑ j, β j * y (n + j.val)))) ∧
      (∀ (c : ℝ), c ≠ 0 →
        (∑ j, c * β j) ≠ 0 ∧
        (IsOneLegStep k (fun j => c * α j) (fun j => c * β j) f h y n ↔
          IsOneLegStep k α β f h y n)) ∧
      (IsOneLegStep 1 (fun j => if j = 0 then -1 else 1)
        (fun _ => (1 / 2 : ℝ)) f h y n ↔
        y (n + 1) - y n = h * f ((1 / 2 : ℝ) * (y (n + 1) + y n))) ∧
      (IsOneLegStep 1 (fun j => if j = 0 then -2 else 2)
        (fun _ => (1 : ℝ)) f h y n ↔
        y (n + 1) - y n = h * f ((1 / 2 : ℝ) * (y (n + 1) + y n)))

end MathlibExt.Analysis.Numerical
