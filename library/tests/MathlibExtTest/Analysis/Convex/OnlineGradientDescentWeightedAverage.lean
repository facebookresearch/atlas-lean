/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Convex.OnlineGradientDescentWeightedAverage
public meta import MathlibExt.Analysis.Convex.OnlineGradientDescentWeightedAverage
public import Mathlib.Algebra.Order.Field.Rat
public meta import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Convex.Mul

/-!
# Tests for weighted averaging in strongly convex online gradient descent

* Executed fixture over `ℚ`, in one dimension with the projection onto `[-1, 1]`: the losses
  `f t y = (α / 2) * (y - c t) ^ 2` with `α = 1` (the strong-convexity inequality at any
  comparator holds with equality), centres `c t ∈ [-1, 1]` from a fixed list, and the steps
  `2 / (α * (t + 2))`. For `T = 1, …, 16`, every comparator `u ∈ {-1, -1/2, 0, 1/2, 1}` and `G`
  the largest gradient norm actually met, it checks exactly the weighted regret bound
  `∑_{t < T} (t + 1) * (f t (x t) - f t u) ≤ T * G ^ 2 / α`, and, for a constant centre, the
  averaged bound `f x̄ - f u ≤ 2 * G ^ 2 / (α * (T + 1))`. It throws otherwise.
* Closed check over `ℝ`: for `f y = y ^ 2`, `α = 2` and the identity projection, the run from
  `x₀` reaches `0` after one step, and the averaged bound gives `x̄ ^ 2 ≤ 4 * x₀ ^ 2 / (T + 1)`.
-/

open MathlibExt.Analysis.Convex.OnlineGradientDescentWeightedAverage
open scoped InnerProductSpace

namespace MathlibExtTest.Analysis.Convex.OnlineGradientDescentWeightedAverage

private meta def clamp (y : ℚ) : ℚ := max (-1) (min 1 y)

private meta def centres : List ℚ :=
  [1, -1, 1/2, -1/3, 1, 0, -1, 3/4, -1/2, 1, -1, 1/5, 2/3, -1, 1, -3/4]

/-- The iterates `x 0 = 1`, `x (t + 1) = clamp (x t - 2 / (α (t + 2)) * (α (x t - c t)))`. -/
private meta def iterates (α : ℚ) (c : ℕ → ℚ) : ℕ → List ℚ
  | 0 => []
  | T + 1 => Id.run do
      let mut x : ℚ := 1
      let mut xs : List ℚ := []
      for t in List.range (T + 1) do
        xs := xs ++ [x]
        x := clamp (x - 2 / (α * ((t : ℚ) + 2)) * (α * (x - c t)))
      return xs

#eval do
  let α : ℚ := 1
  let us : List ℚ := [-1, -1/2, 0, 1/2, 1]
  let loss (c y : ℚ) : ℚ := α / 2 * (y - c) ^ 2
  let mut checks := 0
  -- adversarial centres: the weighted regret bound
  for T in List.range' 1 16 do
    let c : ℕ → ℚ := fun t => centres.getD t 0
    let xs := iterates α c T
    let G := (List.range T).foldl (fun (m : ℚ) (t : ℕ) => max m |α * (xs.getD t 0 - c t)|) 0
    for u in us do
      let lhs := (List.range T).foldl
        (fun (s : ℚ) (t : ℕ) => s + ((t : ℚ) + 1) * (loss (c t) (xs.getD t 0) - loss (c t) u)) 0
      unless lhs ≤ (T : ℚ) * G ^ 2 / α do
        throw (IO.userError s!"T = {T}, u = {u}: weighted regret {lhs} exceeds {T * G ^ 2 / α}")
      checks := checks + 1
  -- a constant centre: the averaged bound
  for T in List.range' 1 16 do
    let c : ℕ → ℚ := fun _ => 1/3
    let xs := iterates α c T
    let G := (List.range T).foldl (fun (m : ℚ) (t : ℕ) => max m |α * (xs.getD t 0 - c t)|) 0
    let xbar := (List.range T).foldl
      (fun (s : ℚ) (t : ℕ) => s + 2 * ((t : ℚ) + 1) / ((T : ℚ) * ((T : ℚ) + 1)) * xs.getD t 0) 0
    for u in us do
      unless loss (1/3) xbar - loss (1/3) u ≤ 2 * G ^ 2 / (α * ((T : ℚ) + 1)) do
        throw (IO.userError s!"T = {T}, u = {u}: the averaged bound fails")
      checks := checks + 1
  IO.println s!"weighted averaging for strongly convex OGD: {checks} exact checks passed"

/-! Closed check over `ℝ` -/

-- The run of the quadratic `y ^ 2` with `α = 2` from `x₀`: one step reaches the minimizer `0`.
private noncomputable def run (x₀ : ℝ) : ℕ → ℝ := fun t => if t = 0 then x₀ else 0

example (x₀ : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    (∑ t ∈ Finset.range T, (2 * ((t : ℝ) + 1) / ((T : ℝ) * ((T : ℝ) + 1))) • run x₀ t) ^ 2 -
        0 ^ 2 ≤ 2 * (2 * |x₀|) ^ 2 / (2 * ((T : ℝ) + 1)) := by
  refine ogd_weighted_average_strongly_convex (K := Set.univ) id (fun y : ℝ => y ^ 2)
    (fun _ y => 2 * y) 2 (2 * |x₀|) (run x₀) 0 two_pos hT (Even.convexOn_pow even_two)
    LipschitzWith.id rfl (fun _ _ => Set.mem_univ _) (fun t _ => ?_) (fun t _ => ?_)
    (fun t _ => ?_)
  · cases t with
    | zero => simp [run]
    | succ t => simp [run]
  · simp only [inner, RCLike.re_to_real, star_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (run x₀ t)]
  · by_cases ht : t = 0
    · simp [run, ht]
    · simp [run, ht]

end MathlibExtTest.Analysis.Convex.OnlineGradientDescentWeightedAverage
