/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: a linear form on the hull of a point list
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.VertexList
import CSLibExt.Computability.Complexity.PolyTime.Combinators

/-!
# Integer linear programming in fixed dimension: a linear form on the hull of a point list

For an integer direction `c` and a nonempty list `V` of rational points, let `k₀` be the ceiling of
the minimum of `c ⬝ v` over `V`, and let `k₀ = 0` when `V` is empty. Computing `k₀` is
polynomial-time (`isPolyTime_ceilMin`). When `V` is nonempty, an integer point `x` of the convex
hull of `V` with `c ⬝ (x - v) ≤ w` for every point `v` of `V` satisfies `k₀ ≤ c ⬝ x ≤ k₀ + w`
(`ceilMin_le_and_le`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Classes (RatEnc toRat)
open Cslib.Complexity.PolynomialEncoding.RatEncArith

/-- **Integer linear form at a real point.** For a natural number $N$, a list $c$ of magnitude–sign
pairs and $x \in \mathbb{R}^N$, the real number $\sum_{j < N} c_j x_j$, where $c_j$ is the integer
decoded from the $j$-th pair of $c$, and $0$ past the end of $c$. -/
def dotR (N : ℕ) (c : List (ℕ × Bool)) (x : Fin N → ℝ) : ℝ := ∑ j : Fin N, (rowEnt c j : ℝ) * x j

private theorem dotR_toPt (N : ℕ) (c : List (ℕ × Bool)) (v : List RatEnc) :
    dotR N c (toPt N v) = (toRat (rowDotQ N (c, v)) : ℝ) := by
  rw [toRat_rowDotQ, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  simp [dotR, toPt]

private theorem convex_dotR_ge (N : ℕ) (c : List (ℕ × Bool)) (m : ℝ) :
    Convex ℝ {x : Fin N → ℝ | m ≤ dotR N c x} :=
  convex_halfSpace_ge ⟨dotProduct_add _, fun a x => dotProduct_smul a _ x⟩ m

/-- **Ceiling of the least value of a linear form.** For a natural number $N$, a list $c$ of
magnitude–sign pairs and a list $V$ of rational vectors, the magnitude–sign pair of the integer
$\lceil \min_{v \in V} \sum_{j < N} c_j v_j \rceil$, where missing entries count as $0$, and the
pair of the integer $0$ when $V$ is empty. -/
def ceilMin (N : ℕ) (q : List (ℕ × Bool) × List (List RatEnc)) : ℕ × Bool :=
  encodeIntILP ⌈toRat (rowDotQ N (q.1, argMin (rowDotQ N) q))⌉

/-- **The ceiling of the least value is polynomial-time.** For a fixed natural number $N$, the map
`ceilMin N` is polynomial-time computable. It sends an integer direction $c$ and a nonempty list $V$
of rational vectors to the magnitude–sign pair of the ceiling of the least value of $c \cdot v$ over
$v \in V$, and an integer direction and the empty list to the pair of $0$. -/
theorem isPolyTime_ceilMin (N : ℕ) : IsPolyTime (ceilMin N) := by
  have h : IsPolyTime fun r : RatEnc => ⌈toRat r⌉ :=
    of_eq (polyNegInt (isPolyTime_ratEncNeg.comp isPolyTime_floor_toRat)) fun r => by
      simp only [Function.comp_apply, toRat_ratEncNeg, Int.floor_neg, neg_neg]
  exact ((comp2 fst (isPolyTime_argMin (isPolyTime_rowDotQ N)) (isPolyTime_rowDotQ N)).comp h).comp
    isPolyTime_encodeIntILP

/-- **A linear form of bounded variation on a hull.** Let $c$ be an integer direction in dimension
$N$, $V$ a nonempty list of rational points of $\mathbb{Q}^N$, $k_0$ the ceiling of the least value
of $c \cdot v$ over $v \in V$, and $w$ a real number. If a point $x \in \mathbb{Z}^N$ of the convex
hull of $V$ in $\mathbb{R}^N$ satisfies $c \cdot x - c \cdot v \le w$ for every $v \in V$, then
$k_0 \le c \cdot x \le k_0 + w$. -/
theorem ceilMin_le_and_le {N : ℕ} (c : List (ℕ × Bool)) {V : List (List RatEnc)} (hVne : V ≠ [])
    {x : Fin N → ℤ} (hx : (fun j => (x j : ℝ)) ∈ convexHull ℝ (toPt N '' {v | v ∈ V})) {w : ℝ}
    (hw : ∀ v ∈ V, dotR N c (fun j => (x j : ℝ)) - dotR N c (toPt N v) ≤ w) :
    decodeIntILP (ceilMin N (c, V)) ≤ ∑ j : Fin N, rowEnt c j * x j ∧
      ((∑ j : Fin N, rowEnt c j * x j : ℤ) : ℝ) ≤ decodeIntILP (ceilMin N (c, V)) + w := by
  obtain ⟨hmem, hle⟩ := argMin_spec (rowDotQ N) c hVne
  set v₀ := argMin (rowDotQ N) (c, V)
  set m := toRat (rowDotQ N (c, v₀))
  have hk : decodeIntILP (ceilMin N (c, V)) = ⌈m⌉ := decode_encodeIntILP _
  have hcast : dotR N c (fun j => (x j : ℝ)) =
      ((∑ j : Fin N, rowEnt c j * x j : ℤ) : ℝ) := by
    simp [dotR]
  rw [hk]
  refine ⟨?_, ?_⟩
  · have hm : (m : ℝ) ≤ dotR N c (fun j => (x j : ℝ)) := by
      refine convexHull_min (fun y hy => ?_) (convex_dotR_ge N c m) hx
      obtain ⟨v, hv, rfl⟩ := hy
      change (m : ℝ) ≤ dotR N c (toPt N v)
      rw [dotR_toPt]
      exact_mod_cast hle v hv
    rw [Int.ceil_le]
    rw [hcast] at hm
    exact_mod_cast hm
  · have h := hw v₀ hmem
    rw [dotR_toPt, hcast] at h
    have hc : (m : ℝ) ≤ ((⌈m⌉ : ℤ) : ℝ) := by exact_mod_cast Int.le_ceil m
    linarith

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
