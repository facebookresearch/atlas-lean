/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.BrownianNearMaximum
public import Cslib.Algorithms.Lean.Query.FreeM
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Near-maximal points of a Brownian motion with at most `10⁵ log²(1/ε)` evaluations on average

An algorithm evaluates a path at points of its choice, one after the other, each point depending on
the values found so far, and returns a point. For a Brownian motion on $[0, 1]$, the algorithm here
returns, for $0 < \varepsilon \le 1/2$, a point whose value is within $\varepsilon$ of the maximum,
except with probability at most $\varepsilon$, after a mean number of evaluations at most $10^5
\log^2(1/\varepsilon)$. It refines dyadic cells level by level and keeps the cells whose end values
plus a confidence width reach the best value found.

## Statements

* `brownianMaxAlgorithm_spec`: the output, its error and the mean number of evaluations.

## References

* [J.-B. Grill, M. Valko and R. Munos, *Optimistic Optimization of a Brownian*, NeurIPS 2018
  (read: Sections 1 to 3 and their proofs)][grill2018optimistic]
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Finset

namespace Cslib.MachineLearning.OptimisticOptimization

/-! ### Programs that evaluate a path -/

/-- **Queries of the value of a path.** A query asks for the value of a path $f : [0, \infty) \to
\mathbb{R}$ at a time $t \ge 0$; its answer is a real number.

Source: introduced here. -/
inductive PathQuery : Type → Type
  | value (t : ℝ≥0) : PathQuery ℝ

/-- **Answers of a path to value queries.** For a path $f : [0, \infty) \to \mathbb{R}$, the answer
to the query of the value at the time $t$ is $f(t)$.

Source: introduced here. -/
def pathOracle (f : ℝ≥0 → ℝ) : {ι : Type} → PathQuery ι → ι
  | _, .value t => f t

/-- **Querying a path at a list of times.** For a list of times $t_1, \dots, t_m \ge 0$, the program
that queries the values of the path at $t_1, \dots, t_m$, one after the other, and returns the list
of the answers; for the empty list it makes no query and returns the empty list.

Source: introduced here. -/
def queryAll : List ℝ≥0 → FreeM PathQuery (List ℝ)
  | [] => pure []
  | t :: ts => do
    let v ← FreeM.lift (PathQuery.value t)
    let vs ← queryAll ts
    pure (v :: vs)

/-- **Midpoint of a dyadic cell.** For natural numbers $h$ and $k$, the midpoint $(2k + 1) /
2^{h+1}$ of the dyadic cell $[k / 2^h, (k + 1) / 2^h]$.

Source: introduced here. -/
noncomputable def cellMid (h k : ℕ) : ℝ≥0 := ((2 * k + 1 : ℕ) : ℝ≥0) / 2 ^ (h + 1)

/-- **Halves of dyadic cells with the values at their ends.** A cell is given by its index $k$ and
two real numbers $a$ and $b$, the values of a path at its left and right ends. For a list of cells
$(k_j, a_j, b_j)$ and a list of real numbers $u_j$, the value at the midpoint of the $j$-th cell,
the result lists, for each $j$ in order, the halves $(2 k_j, a_j, u_j)$ and $(2 k_j + 1, u_j, b_j)$,
and stops at the end of the shorter list.

Source: introduced here. -/
def splitCells : List (ℕ × ℝ × ℝ) → List ℝ → List (ℕ × ℝ × ℝ)
  | c :: cs, u :: us => (2 * c.1, c.2.1, u) :: (2 * c.1 + 1, u, c.2.2) :: splitCells cs us
  | _, _ => []

/-- **Best point after new evaluations.** Start from a point $t^\ast \ge 0$ with a value $v^\ast$,
and read a list of points $t_1, t_2, \dots$ and a list of values $u_1, u_2, \dots$ in order, up to
the end of the shorter list: whenever $u_j > v^\ast$ for the current $v^\ast$, the pair $(t^\ast,
v^\ast)$ is replaced by $(t_j, u_j)$. The result is the last pair.

Source: introduced here. -/
noncomputable def updateBest (best : ℝ≥0 × ℝ) : List ℝ≥0 → List ℝ → ℝ≥0 × ℝ
  | t :: ts, u :: us => updateBest (if best.2 < u then (t, u) else best) ts us
  | _, _ => best

/-- **One level of the search for the maximum of a path.** Let $\eta_0, \eta_1, \dots$ be real
numbers and $h$ a level. From a list of dyadic cells of level $h$, each with the values of the path
at its ends, and a best point with its value, the program queries the path at the midpoints of the
cells, replaces the best point by a queried point of larger value, and keeps the halves $[a, b]$ of
the cells for which $\max(f(a), f(b)) + \eta_{h+1}$ is at least the best value; it returns the kept
halves and the best point.

Source: introduced here. -/
noncomputable def levelStep (η : ℕ → ℝ) (h : ℕ) (st : List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ)) :
    FreeM PathQuery (List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ)) := do
  let pts := st.1.map fun c ↦ cellMid h c.1
  let us ← queryAll pts
  let best := updateBest st.2 pts us
  pure ((splitCells st.1 us).filter fun c ↦ decide (best.2 ≤ max c.2.1 c.2.2 + η (h + 1)), best)

/-- **The first levels of the search for the maximum of a path.** Let $\eta_0, \eta_1, \dots$ be
real numbers and $h \in \mathbb{N}$. From given dyadic cells, each with the values of the path at
its ends, and a best point with its value, the program runs the levels $0, \dots, h - 1$ one after
the other: at each level $h$ it queries the path at the midpoints of the current cells, which have
length $2^{-h}$, replaces the best point by a queried point of larger value, and keeps the halves
$[a, b]$ of the cells for which $\max(f(a), f(b)) + \eta_{h+1}$ is at least the best value found.
For $h = 0$ it makes no query.

Source: introduced here. -/
noncomputable def levels (η : ℕ → ℝ) :
    ℕ → List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ) → FreeM PathQuery (List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ))
  | 0, st => pure st
  | h + 1, st => do
    let st' ← levels η h st
    levelStep η h st'

/-- **Search for the maximum of a path by levels of dyadic cells.** Let $\eta_0, \eta_1, \dots$ be
real numbers and $H \in \mathbb{N}$. The program queries the path at $0$ and $1$, starts from the
cell $[0, 1]$ and from the point $1$ if $f(0) < f(1)$ and $0$ otherwise, runs $H$ levels, where at
each level $h$ it queries the path at the midpoints of the current cells, which have length
$2^{-h}$, replaces the best point by a queried point of larger value, and keeps the halves $[a, b]$
of the cells for which $\max(f(a), f(b)) + \eta_{h+1}$ is at least the best value found, and returns
the best point.

Source: [J.-B. Grill, M. Valko and R. Munos, *Optimistic Optimization of a Brownian*, NeurIPS 2018
(read: Sections 1 to 3 and their proofs)][grill2018optimistic], for an algorithm that splits first
the cell with the largest upper bound $\max(f(a), f(b)) + \eta$; adapted: here all the cells of a
level are split at once, and a half is kept when its upper bound reaches the best value found. -/
noncomputable def levelAlgorithm (η : ℕ → ℝ) (H : ℕ) : FreeM PathQuery ℝ≥0 := do
  let a ← FreeM.lift (PathQuery.value 0)
  let b ← FreeM.lift (PathQuery.value 1)
  let st ← levels η H ([(0, a, b)], if a < b then (1, b) else (0, a))
  pure st.2.1

/-- **Confidence widths of the search for the maximum of a Brownian motion.** For a real number
$\varepsilon$ and $h \in \mathbb{N}$, $\eta_h = \sqrt{10 \log(2^{h+1} / \varepsilon) / 2^h}$, where
$x / 0$ is read as $0$, $\log x$ as $\log |x|$ with $\log 0 = 0$, and the square root of a negative
number as $0$.

Source: [J.-B. Grill, M. Valko and R. Munos, *Optimistic Optimization of a Brownian*, NeurIPS 2018
(read: Sections 1 to 3 and their proofs)][grill2018optimistic], for the widths $\eta(\delta)^2 = (5
\delta / 2) \log(2 / (\varepsilon \delta))$ of a cell of length $\delta$; adapted: here $\delta =
2^{-h}$ and the factor $10$ in place of $5/2$. -/
noncomputable def brownianEta (ε : ℝ) (h : ℕ) : ℝ := √(10 * Real.log (2 ^ (h + 1) / ε) / 2 ^ h)

/-- **Number of levels of the search for the maximum of a Brownian motion.** For a real number
$\varepsilon$, $H = \lceil 3 \log_2(1 / \varepsilon) \rceil + 8$, where $\log_2 x = \log |x| / \log
2$ with $\log 0 = 0$, $1 / 0$ is read as $0$, and the ceiling of a negative number as $0$.

Source: introduced here. -/
noncomputable def brownianLevels (ε : ℝ) : ℕ := ⌈3 * Real.logb 2 (1 / ε)⌉₊ + 8

/-- **Search for the maximum of a path to the precision $\varepsilon$.** For a real number
$\varepsilon$, let $H = \lceil 3 \log_2(1/\varepsilon) \rceil + 8$ and $\eta_h = \sqrt{10
\log(2^{h+1}/\varepsilon) / 2^h}$, with the conventions $x / 0 = 0$, $\log x = \log |x|$, $\log 0 =
0$, the square root and the ceiling of a negative number $0$. The program queries the path at $0$
and $1$, starts from the cell $[0, 1]$ and from the point $1$ if $f(0) < f(1)$ and $0$ otherwise,
runs $H$ levels, where at each level $h$ it queries the path at the midpoints of the current cells,
which have length $2^{-h}$, replaces the best point by a queried point of larger value, and keeps
the halves $[a, b]$ of the cells for which $\max(f(a), f(b)) + \eta_{h+1}$ is at least the best
value found, and returns the best point.

Source: [J.-B. Grill, M. Valko and R. Munos, *Optimistic Optimization of a Brownian*, NeurIPS 2018
(read: Sections 1 to 3 and their proofs)][grill2018optimistic], for an algorithm that splits first
the cell with the largest upper bound, with the widths $\eta(\delta)^2 = (5 \delta / 2) \log(2 /
(\varepsilon \delta))$; adapted: here all the cells of a level are split at once, a half is kept
when its upper bound reaches the best value found, and the widths have the factor $10$ in place of
$5/2$. -/
noncomputable def brownianMaxAlgorithm (ε : ℝ) : FreeM PathQuery ℝ≥0 :=
  levelAlgorithm (brownianEta ε) (brownianLevels ε)

/-! ### The run of the algorithm on a path -/

-- One level on the path `f`.
private noncomputable def simStep (f : ℝ≥0 → ℝ) (η : ℕ → ℝ) (h : ℕ)
    (st : List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ)) : List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ) :=
  ((splitCells st.1 ((st.1.map fun c ↦ cellMid h c.1).map f)).filter fun c ↦
      decide ((updateBest st.2 (st.1.map fun c ↦ cellMid h c.1)
        ((st.1.map fun c ↦ cellMid h c.1).map f)).2 ≤ max c.2.1 c.2.2 + η (h + 1)),
    updateBest st.2 (st.1.map fun c ↦ cellMid h c.1) ((st.1.map fun c ↦ cellMid h c.1).map f))

-- The state after `h` levels on the path `f`.
private noncomputable def sim (f : ℝ≥0 → ℝ) (η : ℕ → ℝ) (st₀ : List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ)) :
    ℕ → List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ)
  | 0 => st₀
  | h + 1 => simStep f η h (sim f η st₀ h)

-- The initial state on the path `f`.
private noncomputable def initState (f : ℝ≥0 → ℝ) : List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ) :=
  ([(0, f 0, f 1)], if f 0 < f 1 then (1, f 1) else (0, f 0))

-- The answers to a list of queries are the values of the path.
private theorem eval_queryAll (f : ℝ≥0 → ℝ) (ts : List ℝ≥0) :
    (queryAll ts).eval (pathOracle f) = ts.map f := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [queryAll, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, ih, List.map_cons]
    rfl

-- A list of queries costs its length.
private theorem countQueries_queryAll (f : ℝ≥0 → ℝ) (ts : List ℝ≥0) :
    (queryAll ts).countQueries (pathOracle f) = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [queryAll, FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.eval_lift,
      FreeM.countQueries_pure, ih, List.length_cons]
    omega

-- The program of the first `h` levels computes their run on the path.
private theorem eval_levels (f : ℝ≥0 → ℝ) (η : ℕ → ℝ) (st₀ : List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ))
    (h : ℕ) : (levels η h st₀).eval (pathOracle f) = sim f η st₀ h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [levels, FreeM.eval_bind, ih, levelStep, eval_queryAll, FreeM.eval_pure]
    rfl

-- The program of the first `h` levels queries the midpoints of the cells of each level.
private theorem countQueries_levels (f : ℝ≥0 → ℝ) (η : ℕ → ℝ)
    (st₀ : List (ℕ × ℝ × ℝ) × (ℝ≥0 × ℝ)) (h : ℕ) :
    (levels η h st₀).countQueries (pathOracle f) =
      ∑ j ∈ Finset.range h, (sim f η st₀ j).1.length := by
  induction h with
  | zero => rfl
  | succ h ih =>
    simp only [levels, FreeM.countQueries_bind, ih, eval_levels, levelStep,
      countQueries_queryAll, FreeM.countQueries_pure, eval_queryAll, Finset.sum_range_succ,
      List.length_map]
    omega

-- The output of the algorithm is the best point of its run.
private theorem eval_levelAlgorithm (f : ℝ≥0 → ℝ) (η : ℕ → ℝ) (H : ℕ) :
    (levelAlgorithm η H).eval (pathOracle f) = (sim f η (initState f) H).2.1 := by
  simp only [levelAlgorithm, FreeM.eval_bind, FreeM.eval_lift, eval_levels, FreeM.eval_pure]
  rfl

-- The algorithm makes `2` queries, then one for each cell of each level.
private theorem countQueries_levelAlgorithm (f : ℝ≥0 → ℝ) (η : ℕ → ℝ) (H : ℕ) :
    (levelAlgorithm η H).countQueries (pathOracle f) =
      2 + ∑ j ∈ Finset.range H, (sim f η (initState f) j).1.length := by
  simp only [levelAlgorithm, FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.eval_lift,
    countQueries_levels, FreeM.countQueries_pure]
  change 1 + (1 + (∑ j ∈ Finset.range H, (sim f η (initState f) j).1.length + 0)) = _
  omega

/-! ### Invariants of the run -/

-- The dyadic point `k / 2^h`.
private noncomputable def dy (h k : ℕ) : ℝ≥0 := (k : ℝ≥0) / 2 ^ h

-- The point `2k / 2^(h+1)` is `k / 2^h`.
private theorem dy_two_mul (h k : ℕ) : dy (h + 1) (2 * k) = dy h k := by
  simp only [dy, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  field_simp

-- The midpoint of the cell `k` of level `h` is the point `2k + 1` of level `h + 1`.
private theorem cellMid_eq (h k : ℕ) : cellMid h k = dy (h + 1) (2 * k + 1) := rfl

-- The point `(2k + 2) / 2^(h+1)` is `(k + 1) / 2^h`.
private theorem dy_two_mul_add_two (h k : ℕ) : dy (h + 1) (2 * k + 1 + 1) = dy h (k + 1) := by
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, dy_two_mul]

-- The points `k / 2^h` with `k ≤ 2^h` lie in `[0, 1]`.
private theorem dy_le_one {h k : ℕ} (hk : k ≤ 2 ^ h) : dy h k ≤ 1 := by
  simp only [dy]
  rw [div_le_one (by positivity)]
  exact_mod_cast hk

-- The halves of the cells.
private theorem mem_splitCells {g : ℕ × ℝ × ℝ → ℝ} {cs : List (ℕ × ℝ × ℝ)} {c' : ℕ × ℝ × ℝ} :
    c' ∈ splitCells cs (cs.map g) ↔
      ∃ c ∈ cs, c' = (2 * c.1, c.2.1, g c) ∨ c' = (2 * c.1 + 1, g c, c.2.2) := by
  induction cs with
  | nil => simp [splitCells]
  | cons c cs ih =>
    simp only [List.map_cons, splitCells, List.mem_cons, ih, exists_eq_or_imp, or_assoc]

-- The indices of the halves are `2k` and `2k + 1`.
private theorem map_fst_splitCells (g : ℕ × ℝ × ℝ → ℝ) (cs : List (ℕ × ℝ × ℝ)) :
    (splitCells cs (cs.map g)).map Prod.fst =
      (cs.map Prod.fst).flatMap fun k ↦ [2 * k, 2 * k + 1] := by
  induction cs with
  | nil => simp [splitCells]
  | cons c cs ih => simp [splitCells, ih]

-- The halves of cells with distinct indices have distinct indices.
private theorem nodup_splitCells (g : ℕ × ℝ × ℝ → ℝ) {cs : List (ℕ × ℝ × ℝ)}
    (hnd : (cs.map Prod.fst).Nodup) : ((splitCells cs (cs.map g)).map Prod.fst).Nodup := by
  rw [map_fst_splitCells, List.nodup_flatMap]
  refine ⟨fun k _ ↦ ?_, hnd.pairwise_of_forall_ne fun a _ b _ hab ↦ ?_⟩
  · simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    omega
  · intro x hx hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    omega

-- The best point after new queries.
private theorem updateBest_spec (f : ℝ≥0 → ℝ) (ts : List ℝ≥0) (best : ℝ≥0 × ℝ)
    (hb : best.2 = f best.1) :
    (updateBest best ts (ts.map f)).2 = f (updateBest best ts (ts.map f)).1 ∧
      ((updateBest best ts (ts.map f)).1 = best.1 ∨ (updateBest best ts (ts.map f)).1 ∈ ts) ∧
      best.2 ≤ (updateBest best ts (ts.map f)).2 ∧
      ∀ t ∈ ts, f t ≤ (updateBest best ts (ts.map f)).2 := by
  induction ts generalizing best with
  | nil => simp [updateBest, hb]
  | cons t ts ih =>
    simp only [List.map_cons, updateBest]
    set b' := if best.2 < f t then (t, f t) else best with hb'
    have hb'2 : b'.2 = f b'.1 := by
      simp only [hb']
      split_ifs
      · rfl
      · exact hb
    have hle : best.2 ≤ b'.2 ∧ f t ≤ b'.2 := by
      simp only [hb']
      split_ifs with h
      · exact ⟨h.le, le_rfl⟩
      · exact ⟨le_rfl, by push Not at h; exact h⟩
    obtain ⟨h1, h2, h3, h4⟩ := ih b' hb'2
    refine ⟨h1, ?_, hle.1.trans h3, ?_⟩
    · rcases h2 with h2 | h2
      · rw [h2]
        simp only [hb']
        split_ifs
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ h2)
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact hle.2.trans h3
      · exact h4 s hs

-- The invariant of the run: cells of level `h` with the values of the path at their ends, below
-- the best value, with distinct indices, and the best point with its value.
private theorem sim_inv (f : ℝ≥0 → ℝ) (η : ℕ → ℝ) (h : ℕ) :
    (∀ c ∈ (sim f η (initState f) h).1, c.1 < 2 ^ h ∧ c.2.1 = f (dy h c.1) ∧
      c.2.2 = f (dy h (c.1 + 1)) ∧ c.2.1 ≤ (sim f η (initState f) h).2.2 ∧
      c.2.2 ≤ (sim f η (initState f) h).2.2) ∧
    ((sim f η (initState f) h).1.map Prod.fst).Nodup ∧
    (sim f η (initState f) h).2.2 = f (sim f η (initState f) h).2.1 ∧
    (sim f η (initState f) h).2.1 ≤ 1 := by
  induction h with
  | zero =>
    simp only [sim, initState, List.mem_singleton, forall_eq, pow_zero, Nat.lt_one_iff,
      List.map_cons, List.map_nil, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_self, true_and]
    have h0 : dy 0 0 = 0 := by simp [dy]
    have h1 : dy 0 (0 + 1) = 1 := by simp [dy]
    rw [h0, h1]
    split_ifs with hlt
    · exact ⟨⟨rfl, rfl, hlt.le, le_rfl⟩, rfl, le_rfl⟩
    · push Not at hlt
      exact ⟨⟨rfl, rfl, le_rfl, hlt⟩, rfl, zero_le⟩
  | succ h ih =>
    obtain ⟨hc, hnd, hb, hb1⟩ := ih
    set st := sim f η (initState f) h with hst
    set pts := st.1.map fun c ↦ cellMid h c.1 with hpts
    have hus : pts.map f = st.1.map fun c ↦ f (cellMid h c.1) := by
      simp only [hpts, List.map_map]
      rfl
    obtain ⟨u1, u2, u3, u4⟩ := updateBest_spec f pts st.2 hb
    have hsim : sim f η (initState f) (h + 1) =
        ((splitCells st.1 (st.1.map fun c ↦ f (cellMid h c.1))).filter fun c ↦
          decide ((updateBest st.2 pts (pts.map f)).2 ≤ max c.2.1 c.2.2 + η (h + 1)),
          updateBest st.2 pts (pts.map f)) := by
      simp only [sim, simStep, ← hst, ← hpts, hus]
    rw [hsim]
    simp only
    refine ⟨fun c' hc' ↦ ?_, ?_, u1, ?_⟩
    · obtain ⟨hc'1, -⟩ := List.mem_filter.1 hc'
      obtain ⟨c, hcmem, hc'eq⟩ := mem_splitCells.1 hc'1
      obtain ⟨k1, k2, k3, k4, k5⟩ := hc c hcmem
      have hmid : f (cellMid h c.1) ≤ (updateBest st.2 pts (pts.map f)).2 :=
        u4 _ (List.mem_map.2 ⟨c, hcmem, rfl⟩)
      rcases hc'eq with rfl | rfl
      · refine ⟨by rw [pow_succ]; omega, by rw [dy_two_mul]; exact k2, by rw [cellMid_eq],
          k4.trans u3, hmid⟩
      · refine ⟨by rw [pow_succ]; omega, by rw [cellMid_eq], ?_, hmid, k5.trans u3⟩
        rw [dy_two_mul_add_two]
        exact k3
    · exact (nodup_splitCells _ hnd).sublist (List.filter_sublist.map _)
    · rcases u2 with h2 | h2
      · rw [h2]
        exact hb1
      · obtain ⟨c, hcmem, hceq⟩ := List.mem_map.1 h2
        rw [← hceq, cellMid_eq]
        exact dy_le_one (by have := (hc c hcmem).1; rw [pow_succ]; omega)

-- The cells kept at level `h + 1` pass the test.
private theorem sim_test (f : ℝ≥0 → ℝ) (η : ℕ → ℝ) (h : ℕ) :
    ∀ c ∈ (sim f η (initState f) (h + 1)).1,
      (sim f η (initState f) (h + 1)).2.2 ≤ max c.2.1 c.2.2 + η (h + 1) := by
  intro c hc
  simp only [sim, simStep] at hc ⊢
  exact of_decide_eq_true (List.mem_filter.1 hc).2

/-! ### The run on a path with good confidence bounds -/

-- If every dyadic cell of level `h ≤ H` rises above its left value by at most `η h`, the cell
-- containing a maximizer is never removed, the best value at level `h ≤ H` is within `η h` of the
-- maximum, and every kept cell of level `1 ≤ h ≤ H` has an end within `2 η h` of the maximum.
private theorem sim_good (f : ℝ≥0 → ℝ) (η : ℕ → ℝ) (H : ℕ) {ts : ℝ≥0} (hts : ts ≤ 1)
    (hmax : ∀ s ≤ 1, f s ≤ f ts)
    (hG : ∀ h ≤ H, ∀ k < 2 ^ h, ∀ s ∈ Icc (dy h k) (dy h (k + 1)), f s ≤ f (dy h k) + η h) :
    (∀ h ≤ H, f ts - η h ≤ (sim f η (initState f) h).2.2) ∧
    (∀ h, 1 ≤ h → h ≤ H → ∀ c ∈ (sim f η (initState f) h).1,
      f ts - 2 * η h ≤ max c.2.1 c.2.2) := by
  -- the cell containing the maximizer is kept
  have hK : ∀ h ≤ H, ∃ c ∈ (sim f η (initState f) h).1, dy h c.1 ≤ ts ∧ ts ≤ dy h (c.1 + 1) := by
    intro h
    induction h with
    | zero =>
      intro _
      refine ⟨(0, f 0, f 1), by simp [sim, initState], by simp [dy], by simpa [dy] using hts⟩
    | succ h ih =>
      intro hh
      obtain ⟨c, hc, hl, hr⟩ := ih (by omega)
      obtain ⟨k1, k2, k3, -, -⟩ := (sim_inv f η h).1 c hc
      obtain ⟨-, -, hb, hb1⟩ := sim_inv f η (h + 1)
      set st := sim f η (initState f) h with hst
      have hmem : ∀ c' ∈ splitCells st.1 (st.1.map fun c ↦ f (cellMid h c.1)),
          dy (h + 1) c'.1 ≤ ts → ts ≤ dy (h + 1) (c'.1 + 1) →
          c'.1 < 2 ^ (h + 1) → c'.2.1 = f (dy (h + 1) c'.1) →
          c' ∈ (sim f η (initState f) (h + 1)).1 := by
        intro c' hc' hl' hr' hk' hv'
        have hsim : (sim f η (initState f) (h + 1)).1 =
            (splitCells st.1 (st.1.map fun c ↦ f (cellMid h c.1))).filter fun c ↦
              decide ((sim f η (initState f) (h + 1)).2.2 ≤ max c.2.1 c.2.2 + η (h + 1)) := by
          simp only [sim, simStep, ← hst, List.map_map]
          rfl
        rw [hsim, List.mem_filter, decide_eq_true_eq]
        refine ⟨hc', ?_⟩
        rw [hb]
        have h1 := hmax _ hb1
        have h2 := hG (h + 1) hh c'.1 hk' ts ⟨hl', hr'⟩
        rw [← hv'] at h2
        have h3 := le_max_left c'.2.1 c'.2.2
        linarith
      by_cases hm : ts ≤ cellMid h c.1
      · refine ⟨(2 * c.1, c.2.1, f (cellMid h c.1)), hmem _ ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
        · exact mem_splitCells.2 ⟨c, hc, Or.inl rfl⟩
        all_goals simp only
        all_goals first
          | (rw [dy_two_mul]; exact hl)
          | (rw [← cellMid_eq]; exact hm)
          | (rw [pow_succ]; omega)
          | (rw [dy_two_mul]; exact k2)
      · push Not at hm
        refine ⟨(2 * c.1 + 1, f (cellMid h c.1), c.2.2), hmem _ ?_ ?_ ?_ ?_ ?_, ?_, ?_⟩
        · exact mem_splitCells.2 ⟨c, hc, Or.inr rfl⟩
        all_goals simp only
        all_goals first
          | (rw [← cellMid_eq]; exact hm.le)
          | (rw [dy_two_mul_add_two]; exact hr)
          | (rw [pow_succ]; omega)
          | rfl
  have hbest : ∀ h ≤ H, f ts - η h ≤ (sim f η (initState f) h).2.2 := by
    intro h hh
    obtain ⟨c, hc, hl, hr⟩ := hK h hh
    obtain ⟨k1, k2, -, k4, -⟩ := (sim_inv f η h).1 c hc
    have := hG h hh c.1 k1 ts ⟨hl, hr⟩
    rw [← k2] at this
    linarith
  refine ⟨hbest, fun h h1 hh c hc ↦ ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
  have h2 := sim_test f η j c hc
  have h3 := hbest (j + 1) hh
  linarith

-- A list of cells with distinct indices, each with an end in `A`, has at most `2 |A|` cells.
private theorem length_le_two_mul_card {S : List (ℕ × ℝ × ℝ)} (hnd : (S.map Prod.fst).Nodup)
    {A : Finset ℕ} (hA : ∀ c ∈ S, c.1 ∈ A ∨ c.1 + 1 ∈ A) : S.length ≤ 2 * A.card := by
  classical
  have hlen : S.length = (S.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hsub : (S.map Prod.fst).toFinset ⊆ A ∪ A.image (fun j ↦ j - 1) := by
    intro k hk
    simp only [List.mem_toFinset, List.mem_map] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    rcases hA c hc with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨c.1 + 1, h, by omega⟩)
  rw [hlen]
  calc _ ≤ (A ∪ A.image (fun j ↦ j - 1)).card := Finset.card_le_card hsub
    _ ≤ A.card + (A.image (fun j ↦ j - 1)).card := Finset.card_union_le _ _
    _ ≤ A.card + A.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * A.card := by ring

-- A list of cells with distinct indices below `2^h` has at most `2^h` cells.
private theorem length_le_pow {S : List (ℕ × ℝ × ℝ)} (hnd : (S.map Prod.fst).Nodup) {h : ℕ}
    (hS : ∀ c ∈ S, c.1 < 2 ^ h) : S.length ≤ 2 ^ h := by
  classical
  have hlen : S.length = (S.map Prod.fst).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  have hsub : (S.map Prod.fst).toFinset ⊆ Finset.range (2 ^ h) := by
    intro k hk
    simp only [List.mem_toFinset, List.mem_map] at hk
    obtain ⟨c, hc, rfl⟩ := hk
    exact Finset.mem_range.2 (hS c hc)
  rw [hlen]
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)

/-! ### The constants -/

-- `log(2^(h+1)/ε) = (h + 1) log 2 + log(1/ε)`, which is nonnegative for `0 < ε ≤ 1`.
private theorem log_pow_div {ε : ℝ} (hε0 : 0 < ε) (h : ℕ) :
    Real.log (2 ^ (h + 1) / ε) = (h + 1) * Real.log 2 + Real.log (1 / ε) := by
  rw [Real.log_div (by positivity) hε0.ne', Real.log_pow, one_div, Real.log_inv]
  push_cast
  ring

-- `log(1/ε) ≥ 0` for `0 < ε ≤ 1`.
private theorem log_inv_nonneg {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) : 0 ≤ Real.log (1 / ε) :=
  Real.log_nonneg (by rw [le_div_iff₀ hε0]; linarith)

-- `η_h² = 10 log(2^(h+1)/ε) / 2^h`.
private theorem brownianEta_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h : ℕ) :
    brownianEta ε h ^ 2 = 10 * Real.log (2 ^ (h + 1) / ε) / 2 ^ h := by
  rw [brownianEta, Real.sq_sqrt]
  rw [log_pow_div hε0]
  have := log_inv_nonneg hε0 hε1
  have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  positivity

-- `exp(-η_h² / (2 / 2^h)) = (ε / 2^(h+1))^5`.
private theorem exp_neg_brownianEta {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (h : ℕ) :
    Real.exp (-brownianEta ε h ^ 2 / (2 * (1 / 2 ^ h))) = (ε / 2 ^ (h + 1)) ^ 5 := by
  rw [brownianEta_sq hε0 hε1]
  have e : -(10 * Real.log (2 ^ (h + 1) / ε) / 2 ^ h) / (2 * (1 / 2 ^ h)) =
      -((5 : ℕ) * Real.log (2 ^ (h + 1) / ε)) := by
    field_simp
    push_cast
    ring
  rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity), ← inv_pow, inv_div]

-- The levels: `3 log(1/ε) + 8 log 2 ≤ H log 2 < 3 log(1/ε) + 9 log 2`.
private theorem brownianLevels_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    3 * Real.log (1 / ε) + 8 * Real.log 2 ≤ brownianLevels ε * Real.log 2 ∧
      (brownianLevels ε : ℝ) * Real.log 2 < 3 * Real.log (1 / ε) + 9 * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : 0 ≤ 3 * Real.logb 2 (1 / ε) := by
    have := log_inv_nonneg hε0 hε1
    rw [Real.logb]
    positivity
  have h1 := Nat.le_ceil (3 * Real.logb 2 (1 / ε))
  have h2 := Nat.ceil_lt_add_one hx
  have hb : 3 * Real.logb 2 (1 / ε) * Real.log 2 = 3 * Real.log (1 / ε) := by
    rw [Real.logb]
    field_simp
  simp only [brownianLevels]
  push_cast
  constructor
  · nlinarith
  · nlinarith

-- `256 / ε³ ≤ 2^H ≤ 512 / ε³`.
private theorem two_pow_brownianLevels {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    256 / ε ^ 3 ≤ (2 : ℝ) ^ brownianLevels ε ∧ (2 : ℝ) ^ brownianLevels ε ≤ 512 / ε ^ 3 := by
  obtain ⟨h1, h2⟩ := brownianLevels_bounds hε0 hε1
  have hlog : ∀ x : ℝ, 0 < x → Real.log (x / ε ^ 3) = Real.log x + 3 * Real.log (1 / ε) := by
    intro x hx
    rw [Real.log_div hx.ne' (by positivity), Real.log_pow, one_div, Real.log_inv]
    push_cast
    ring
  have h256 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]
    norm_num
  have h512 : Real.log 512 = 9 * Real.log 2 := by
    rw [show (512 : ℝ) = 2 ^ 9 by norm_num, Real.log_pow]
    norm_num
  have hp : Real.log ((2 : ℝ) ^ brownianLevels ε) = brownianLevels ε * Real.log 2 :=
    Real.log_pow _ _
  constructor
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), hlog 256 (by norm_num), hp, h256]
    linarith
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), hlog 512 (by norm_num), hp, h512]
    linarith

-- At the last level the confidence width is at most `ε`.
private theorem brownianEta_levels_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    brownianEta ε (brownianLevels ε) ≤ ε := by
  have hε1' : ε ≤ 1 := by linarith
  obtain ⟨-, h2⟩ := brownianLevels_bounds hε0 hε1'
  obtain ⟨h256, -⟩ := two_pow_brownianLevels hε0 hε1'
  set H := brownianLevels ε
  set L := Real.log (1 / ε) with hL
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 0.7 := by
    have := Real.log_two_lt_d9
    linarith
  have hL0 : 0 ≤ L := log_inv_nonneg hε0 hε1'
  have hεL : ε * L ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 / ε by positivity)
    have h' : ε * (1 / ε - 1) = 1 - ε := by field_simp
    nlinarith
  have hsq : brownianEta ε H ^ 2 ≤ ε ^ 2 := by
    rw [brownianEta_sq hε0 hε1', log_pow_div hε0]
    have hpos : (0 : ℝ) < 2 ^ H := by positivity
    rw [div_le_iff₀ hpos]
    have h3 : ε ^ 2 * (256 / ε ^ 3) ≤ ε ^ 2 * 2 ^ H :=
      mul_le_mul_of_nonneg_left h256 (by positivity)
    have h4 : ε ^ 2 * (256 / ε ^ 3) = 256 / ε := by field_simp
    rw [h4] at h3
    have h5 : 10 * ((H + 1) * Real.log 2 + L) ≤ 256 / ε := by
      rw [le_div_iff₀ hε0]
      nlinarith
    linarith
  have h0 : 0 ≤ brownianEta ε H := Real.sqrt_nonneg _
  nlinarith

-- `Σ_{h ≤ H} 2^h (ε / 2^(h+1))^5 ≤ ε^5 / 30`.
private theorem sum_pow_mul_le (ε : ℝ) (hε0 : 0 ≤ ε) (H : ℕ) :
    ∑ h ∈ Finset.range (H + 1), (2 : ℝ) ^ h * (ε / 2 ^ (h + 1)) ^ 5 ≤ ε ^ 5 / 30 := by
  have e : ∀ h : ℕ, (2 : ℝ) ^ h * (ε / 2 ^ (h + 1)) ^ 5 = ε ^ 5 / 32 * (1 / 16) ^ h := by
    intro h
    rw [div_pow, ← pow_mul, one_div_pow, show (16 : ℝ) ^ h = (2 ^ h) ^ 4 by
      rw [← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, mul_comm]]
    field_simp
    ring
  simp only [e, ← Finset.mul_sum]
  have hg : ∑ i ∈ Finset.range (H + 1), (1 / 16 : ℝ) ^ i ≤ 16 / 15 := by
    rw [geom_sum_eq (by norm_num)]
    have : (0 : ℝ) ≤ (1 / 16) ^ (H + 1) := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have : ε ^ 5 / 32 * (16 / 15) = ε ^ 5 / 30 := by ring
  rw [← this]
  exact mul_le_mul_of_nonneg_left hg (by positivity)

-- The final count: the bound on the mean number of queries is at most `10^5 log²(1/ε)`.
private theorem final_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    3 + ∑ h ∈ Finset.Ico 1 (brownianLevels ε),
        2 * (2 + 8 * √2 / π * 2 ^ h * (2 * brownianEta ε h) ^ 2) +
      2 ^ brownianLevels ε * (ε ^ 5 / 30) ≤ 100000 * Real.log (1 / ε) ^ 2 := by
  have hε1' : ε ≤ 1 := by linarith
  obtain ⟨-, hH⟩ := brownianLevels_bounds hε0 hε1'
  obtain ⟨-, h512⟩ := two_pow_brownianLevels hε0 hε1'
  set H := brownianLevels ε with hHdef
  set L := Real.log (1 / ε) with hL
  set ℓ := Real.log 2 with hℓ
  have hl0 : 0.693 < ℓ := by
    have := Real.log_two_gt_d9
    linarith
  have hl1 : ℓ < 0.6932 := by
    have := Real.log_two_lt_d9
    linarith
  have hLl : ℓ ≤ L := by
    rw [hL, hℓ]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε0]; linarith)
  have hH8 : (8 : ℝ) ≤ H := by
    have : 8 ≤ H := Nat.le_add_left _ _
    exact_mod_cast this
  -- the terms
  have hsqrt : √2 < 1.4143 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpi := Real.pi_gt_d2
  have hc : 8 * √2 / π * 4 * 10 ≤ 145 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have hterm : ∀ h ∈ Finset.Ico 1 H,
      2 * (2 + 8 * √2 / π * 2 ^ h * (2 * brownianEta ε h) ^ 2) ≤ 2 * (2 + 145 * (H * ℓ + L)) := by
    intro h hh
    simp only [Finset.mem_Ico] at hh
    have hsq := brownianEta_sq hε0 hε1' h
    have e : 8 * √2 / π * 2 ^ h * (2 * brownianEta ε h) ^ 2 =
        8 * √2 / π * 4 * 10 * Real.log (2 ^ (h + 1) / ε) := by
      rw [mul_pow, hsq]
      field_simp
      ring
    rw [e, log_pow_div hε0]
    have hh1 : ((h : ℝ) + 1) * ℓ ≤ H * ℓ := by
      have : (h : ℝ) + 1 ≤ H := by exact_mod_cast hh.2
      nlinarith
    have hlog : 0 ≤ ((h : ℝ) + 1) * ℓ + L := by nlinarith
    nlinarith
  have hsum : ∑ h ∈ Finset.Ico 1 H, 2 * (2 + 8 * √2 / π * 2 ^ h * (2 * brownianEta ε h) ^ 2) ≤
      (H - 1) * (2 * (2 + 145 * (H * ℓ + L))) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : 1 ≤ H := by rw [hHdef, brownianLevels]; omega
    push_cast [this]
    ring
  have hbad : (2 : ℝ) ^ H * (ε ^ 5 / 30) ≤ 5 := by
    have h1 : (2 : ℝ) ^ H * (ε ^ 5 / 30) ≤ 512 / ε ^ 3 * (ε ^ 5 / 30) :=
      mul_le_mul_of_nonneg_right h512 (by positivity)
    have h2 : 512 / ε ^ 3 * (ε ^ 5 / 30) = 512 * ε ^ 2 / 30 := by field_simp
    have h3 : ε ^ 2 ≤ 1 / 4 := by nlinarith
    linarith
  -- the arithmetic
  have hA : ((H : ℝ) - 1) * ℓ ≤ 11 * L := by nlinarith
  have hB : 2 + 145 * (H * ℓ + L) ≤ 1890 * L := by nlinarith
  have hA' : (H : ℝ) - 1 ≤ 16 * L := by
    have : ((H : ℝ) - 1) * 0.693 ≤ ((H : ℝ) - 1) * ℓ := by nlinarith
    nlinarith
  have hL0 : 0 ≤ L := hLl.trans' (by linarith)
  have hmain : ((H : ℝ) - 1) * (2 * (2 + 145 * (H * ℓ + L))) ≤ 16 * L * (2 * (1890 * L)) := by
    have h1 : 0 ≤ (H : ℝ) - 1 := by linarith
    have h2 : 0 ≤ 2 + 145 * (H * ℓ + L) := by nlinarith
    calc ((H : ℝ) - 1) * (2 * (2 + 145 * (H * ℓ + L)))
        ≤ ((H : ℝ) - 1) * (2 * (1890 * L)) := by gcongr
      _ ≤ 16 * L * (2 * (1890 * L)) := by gcongr
  have h8 : (8 : ℝ) ≤ 17 * L ^ 2 := by nlinarith
  nlinarith

/-! ### The probability of the bad event -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

-- Consecutive points of level `h` are `1 / 2^h` apart.
private theorem dy_succ (h k : ℕ) : dy h (k + 1) = dy h k + 1 / 2 ^ h := by
  simp only [dy, Nat.cast_add, Nat.cast_one, add_div]

-- With probability at least `1 - ε^5/30`, no dyadic cell of level `h ≤ H` rises above its left
-- value by more than `η_h`.
private theorem measure_not_good_le (hB : IsBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous (W · ω)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    P {ω | ¬ ∀ h ≤ brownianLevels ε, ∀ k < 2 ^ h, ∀ s ∈ Icc (dy h k) (dy h (k + 1)),
      W s ω ≤ W (dy h k) ω + brownianEta ε h} ≤ ENNReal.ofReal (ε ^ 5 / 30) := by
  set H := brownianLevels ε
  have hsub : {ω | ¬ ∀ h ≤ H, ∀ k < 2 ^ h, ∀ s ∈ Icc (dy h k) (dy h (k + 1)),
      W s ω ≤ W (dy h k) ω + brownianEta ε h} ⊆
      ⋃ h ∈ Finset.range (H + 1), ⋃ k ∈ Finset.range (2 ^ h),
        {ω | ∃ s ∈ Icc (dy h k) (dy h k + 1 / 2 ^ h), W (dy h k) ω + brownianEta ε h < W s ω} := by
    intro ω hω
    simp only [mem_ofPred_eq, not_forall, not_le, exists_prop] at hω
    obtain ⟨h, hh, k, hk, s, hs, hlt⟩ := hω
    simp only [mem_iUnion, Finset.mem_range, mem_ofPred_eq, exists_prop]
    refine ⟨h, by omega, k, hk, s, ?_, hlt⟩
    rwa [← dy_succ]
  have hk : ∀ h k, P {ω | ∃ s ∈ Icc (dy h k) (dy h k + 1 / 2 ^ h),
      W (dy h k) ω + brownianEta ε h < W s ω} ≤ ENNReal.ofReal ((ε / 2 ^ (h + 1)) ^ 5) := by
    intro h k
    have := (measure_rise_and_near_max_le hB hWm hWc (η := brownianEta ε h)
      (Real.sqrt_nonneg _)).1 (dy h k) (1 / 2 ^ h) (by positivity)
    refine this.trans_eq ?_
    rw [← exp_neg_brownianEta hε0 hε1 h]
    push_cast
    rfl
  calc P _ ≤ P (⋃ h ∈ Finset.range (H + 1), ⋃ k ∈ Finset.range (2 ^ h),
        {ω | ∃ s ∈ Icc (dy h k) (dy h k + 1 / 2 ^ h), W (dy h k) ω + brownianEta ε h < W s ω}) :=
        measure_mono hsub
    _ ≤ ∑ h ∈ Finset.range (H + 1), ∑ k ∈ Finset.range (2 ^ h),
        P {ω | ∃ s ∈ Icc (dy h k) (dy h k + 1 / 2 ^ h), W (dy h k) ω + brownianEta ε h < W s ω} :=
        (measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun h _ ↦ measure_biUnion_finset_le _ _)
    _ ≤ ∑ h ∈ Finset.range (H + 1), ∑ _k ∈ Finset.range (2 ^ h),
        ENNReal.ofReal ((ε / 2 ^ (h + 1)) ^ 5) :=
        Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun k _ ↦ hk h k
    _ = ENNReal.ofReal (∑ h ∈ Finset.range (H + 1), (2 : ℝ) ^ h * (ε / 2 ^ (h + 1)) ^ 5) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun h _ ↦ by positivity]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
    _ ≤ ENNReal.ofReal (ε ^ 5 / 30) := ENNReal.ofReal_le_ofReal (sum_pow_mul_le ε hε0.le H)

-- A continuous path attains its maximum on `[0, 1]`.
private theorem exists_max (f : ℝ≥0 → ℝ) (hf : Continuous f) :
    ∃ ts ≤ (1 : ℝ≥0), (∀ s ≤ 1, f s ≤ f ts) ∧ (⨆ s : Icc (0 : ℝ≥0) 1, f s) = f ts := by
  obtain ⟨ts, hts, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (zero_le_one' ℝ≥0))
    hf.continuousOn
  have hle : ∀ s ≤ (1 : ℝ≥0), f s ≤ f ts := fun s hs ↦ hmax ⟨zero_le, hs⟩
  refine ⟨ts, hts.2, hle, le_antisymm (ciSup_le fun s ↦ hle s s.2.2) ?_⟩
  have hb := (isCompact_Icc.bddAbove_image hf.continuousOn : BddAbove (f '' Icc 0 1))
  have hbdd : BddAbove (range fun r : Icc (0 : ℝ≥0) 1 ↦ f r) :=
    hb.mono (by rintro _ ⟨r, rfl⟩; exact ⟨_, r.2, rfl⟩)
  exact le_ciSup hbdd ⟨ts, hts⟩

-- `Σ_{h < H} 2^h + 1 = 2^H`.
private theorem sum_two_pow_add_one (H : ℕ) : ∑ h ∈ Finset.range H, 2 ^ h + 1 = 2 ^ H := by
  induction H with
  | zero => rfl
  | succ H ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-! ### The algorithm on one path -/

-- The output is a point of `[0, 1]`.
private theorem eval_le_one (f : ℝ≥0 → ℝ) (ε : ℝ) :
    (brownianMaxAlgorithm ε).eval (pathOracle f) ≤ 1 := by
  rw [brownianMaxAlgorithm, eval_levelAlgorithm]
  exact (sim_inv f _ _).2.2.2

-- On a path with good confidence bounds, the output is within `ε` of the maximum.
private theorem le_eval_of_good (f : ℝ≥0 → ℝ) (hf : Continuous f) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε ≤ 1 / 2)
    (hG : ∀ h ≤ brownianLevels ε, ∀ k < 2 ^ h, ∀ s ∈ Icc (dy h k) (dy h (k + 1)),
      f s ≤ f (dy h k) + brownianEta ε h) :
    (⨆ s : Icc (0 : ℝ≥0) 1, f s) - ε ≤ f ((brownianMaxAlgorithm ε).eval (pathOracle f)) := by
  obtain ⟨ts, hts, hle, hM⟩ := exists_max f hf
  obtain ⟨hbest, -⟩ := sim_good f (brownianEta ε) (brownianLevels ε) hts hle hG
  rw [brownianMaxAlgorithm, eval_levelAlgorithm, hM]
  have h1 := hbest (brownianLevels ε) le_rfl
  have h2 := brownianEta_levels_le hε0 hε1
  rw [← (sim_inv f _ _).2.2.1]
  linarith

-- The number of queries is at most `3 + Σ_{1 ≤ h < H} 2 N_h` on a path with good confidence
-- bounds, `N_h` being the number of points `k / 2^h` within `2 η_h` of the maximum, and at most
-- `2^H + 1` on every path.
open Classical in
private theorem countQueries_le (f : ℝ≥0 → ℝ) (hf : Continuous f) (ε : ℝ) :
    ((brownianMaxAlgorithm ε).countQueries (pathOracle f) : ℝ≥0∞) ≤
      (3 + ∑ h ∈ Finset.Ico 1 (brownianLevels ε), 2 * (#{k ∈ Finset.range (2 ^ h + 1) |
        (⨆ s : Icc (0 : ℝ≥0) 1, f s) - 2 * brownianEta ε h ≤ f (dy h k)} : ℝ≥0∞)) +
      (if ∀ h ≤ brownianLevels ε, ∀ k < 2 ^ h, ∀ s ∈ Icc (dy h k) (dy h (k + 1)),
          f s ≤ f (dy h k) + brownianEta ε h then 0 else (2 : ℝ≥0∞) ^ brownianLevels ε) := by
  set H := brownianLevels ε with hH
  set η := brownianEta ε with hη
  have hH1 : 1 ≤ H := by rw [hH, brownianLevels]; omega
  rw [brownianMaxAlgorithm, countQueries_levelAlgorithm]
  split_ifs with hG
  · obtain ⟨ts, hts, hle, hM⟩ := exists_max f hf
    obtain ⟨-, hcell⟩ := sim_good f η H hts hle hG
    rw [add_zero, hM]
    have hS0 : (sim f η (initState f) 0).1.length = 1 := rfl
    have hsplit : ∑ j ∈ Finset.range H, (sim f η (initState f) j).1.length =
        1 + ∑ j ∈ Finset.Ico 1 H, (sim f η (initState f) j).1.length := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), hS0]
    have hlev : ∀ j ∈ Finset.Ico 1 H, (sim f η (initState f) j).1.length ≤
        2 * #{k ∈ Finset.range (2 ^ j + 1) | f ts - 2 * η j ≤ f (dy j k)} := by
      intro j hj
      simp only [Finset.mem_Ico] at hj
      obtain ⟨hc, hnd, -, -⟩ := sim_inv f η j
      refine length_le_two_mul_card hnd fun c hcmem ↦ ?_
      obtain ⟨k1, k2, k3, -, -⟩ := hc c hcmem
      have := hcell j hj.1 hj.2.le c hcmem
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases le_max_iff.1 this with h | h
      · left
        exact ⟨by omega, by rw [← k2]; exact h⟩
      · right
        exact ⟨by omega, by rw [← k3]; exact h⟩
    have hnat : 2 + ∑ j ∈ Finset.range H, (sim f η (initState f) j).1.length ≤
        3 + ∑ j ∈ Finset.Ico 1 H, 2 * #{k ∈ Finset.range (2 ^ j + 1) |
          f ts - 2 * η j ≤ f (dy j k)} := by
      rw [hsplit]
      have := Finset.sum_le_sum hlev
      omega
    exact_mod_cast hnat
  · have hpow : ∀ j, (sim f η (initState f) j).1.length ≤ 2 ^ j := fun j ↦
      length_le_pow (sim_inv f η j).2.1 fun c hc ↦ ((sim_inv f η j).1 c hc).1
    have hnat : 2 + ∑ j ∈ Finset.range H, (sim f η (initState f) j).1.length ≤ 3 + 2 ^ H := by
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range H) ↦ hpow j
      have h2 := sum_two_pow_add_one H
      omega
    calc ((2 + ∑ j ∈ Finset.range H, (sim f η (initState f) j).1.length : ℕ) : ℝ≥0∞)
        ≤ ((3 + 2 ^ H : ℕ) : ℝ≥0∞) := by exact_mod_cast hnat
      _ = 3 + 2 ^ H := by push_cast; rfl
      _ ≤ _ := by gcongr; exact le_add_right le_rfl

/-! ### The theorem -/

/-- **For $0 < \varepsilon \le 1/2$, a search by levels of dyadic cells finds a point where a
Brownian motion is within $\varepsilon$ of its maximum on $[0, 1]$, except with probability at most
$\varepsilon$, with a mean number of evaluations at most $10^5 \log^2(1/\varepsilon)$.** An
algorithm here is a program that evaluates a path $f : [0, \infty) \to \mathbb{R}$ at points of its
choice, one after the other, and returns a point: a decision tree in which each query may depend on
the values returned by the earlier ones. On a path $f$ it returns a point $\hat t(f)$, and $N(f)$ is
the number of queries it makes on the way.

For $0 < \varepsilon \le 1/2$, the algorithm used here has
$H = \lceil 3 \log_2(1/\varepsilon) \rceil + 8$ levels and the confidence widths
$\eta_h = \sqrt{10 \cdot 2^{-h} \log(2^{h+1}/\varepsilon)}$. It evaluates $f$ at $0$ and $1$ and
starts from the single cell $[0, 1]$. At each level $h = 0, \dots, H - 1$ it evaluates $f$ at the
midpoints of the current cells, which have length $2^{-h}$, and keeps the halves $[a, b]$ for
which $\max(f(a), f(b)) + \eta_{h+1}$ is at least the largest value found so far. At the end it
returns a point with the largest value found.

Let $W$ be a Brownian motion whose values $W_t$ are measurable and whose paths are continuous,
and let $M = \max_{0 \le s \le 1} W_s$. Then:

1. $\hat t \in [0, 1]$;
2. $P(W_{\hat t} < M - \varepsilon) \le \varepsilon$;
3. $E[N] \le 10^5 \log^2(1/\varepsilon)$.

The algorithm is fixed before the Brownian motion. The mean in item 3 is the lower Lebesgue integral
of $N$; the proof bounds $N$ by a measurable count of grid points plus $2^H$ times the indicator of
the complement of the event below, whose measurability is not used. The proof works on an event of
probability at least $1 - \varepsilon^5/30$ on which no dyadic cell of level $h \le H$ rises above
the value at its left end by more than $\eta_h$. Then the cell that contains a maximizer is never
removed, the best value is within $\eta_H \le \varepsilon$ of $M$, and each cell kept at level $h$
has an end within $2\eta_h$ of $M$. The proof bounds the mean number of grid points within $2\eta_h$
of the maximum at each level by a constant times $\log(1/\varepsilon)$, from a bound of order
$\eta^2$ on the probability that a time is within $\eta$ of the maximum.

Source: [J.-B. Grill, M. Valko and R. Munos, *Optimistic Optimization of a Brownian*, NeurIPS
2018 (read: Sections 1 to 3 and their proofs)][grill2018optimistic], for the problem, the
theorem, with an algorithm that splits first the cell with the largest upper bound, the
confidence widths and the plan of the proof. Derived here: the level-by-level algorithm, the
count of near-maximal points from the independence of the past and the future of a time, in
place of the Brownian meander, the model of algorithms as programs of evaluation queries, and
the explicit constants. -/
theorem brownianMaxAlgorithm_spec (hB : IsBrownianReal W P) (hWm : ∀ t, Measurable (W t))
    (hWc : ∀ ω, Continuous (W · ω)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    (∀ ω, (brownianMaxAlgorithm ε).eval (pathOracle (W · ω)) ≤ 1) ∧
    P {ω | W ((brownianMaxAlgorithm ε).eval (pathOracle (W · ω))) ω <
      (⨆ s : Icc (0 : ℝ≥0) 1, W s ω) - ε} ≤ ENNReal.ofReal ε ∧
    ∫⁻ ω, ((brownianMaxAlgorithm ε).countQueries (pathOracle (W · ω)) : ℝ≥0∞) ∂P ≤
      ENNReal.ofReal (100000 * Real.log (1 / ε) ^ 2) := by
  classical
  have hε1' : ε ≤ 1 := by linarith
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  set H := brownianLevels ε with hH
  set η := brownianEta ε with hη
  set Bad : Set Ω := {ω | ¬ ∀ h ≤ H, ∀ k < 2 ^ h, ∀ s ∈ Icc (dy h k) (dy h (k + 1)),
    W s ω ≤ W (dy h k) ω + η h} with hBad
  have hPBad : P Bad ≤ ENNReal.ofReal (ε ^ 5 / 30) := measure_not_good_le hB hWm hWc hε0 hε1'
  refine ⟨fun ω ↦ eval_le_one _ ε, ?_, ?_⟩
  · -- the output is within `ε` of the maximum outside the bad event
    have hsub : {ω | W ((brownianMaxAlgorithm ε).eval (pathOracle (W · ω))) ω <
        (⨆ s : Icc (0 : ℝ≥0) 1, W s ω) - ε} ⊆ Bad := by
      intro ω hω
      simp only [mem_ofPred_eq] at hω
      by_contra hG
      simp only [hBad, mem_ofPred_eq, not_not] at hG
      have := le_eval_of_good (W · ω) (hWc ω) hε0 hε1 hG
      linarith
    refine (measure_mono hsub).trans (hPBad.trans (ENNReal.ofReal_le_ofReal ?_))
    have : ε ^ 5 ≤ ε := by
      have h4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε0.le hε1'
      nlinarith [pow_succ ε 4]
    linarith
  -- the mean number of queries
  obtain ⟨F, hF, hpeak⟩ := peak_factor 1
  have hMm : Measurable fun ω ↦ ⨆ s : Icc (0 : ℝ≥0) 1, W s ω := by
    have : (fun ω ↦ ⨆ s : Icc (0 : ℝ≥0) 1, W s ω) = fun ω ↦ F (fun r ↦ W r ω) :=
      funext fun ω ↦ (hpeak _ (hWc ω)).symm
    rw [this]
    exact hF.comp (Measurable.of_eval hWm)
  set cnt : ℕ → Ω → ℝ≥0∞ := fun h ω ↦ (#{k ∈ Finset.range (2 ^ h + 1) |
    (⨆ s : Icc (0 : ℝ≥0) 1, W s ω) - 2 * η h ≤ W (dy h k) ω} : ℝ≥0∞) with hcnt
  have hcntm : ∀ h, Measurable (cnt h) := by
    intro h
    have e : cnt h = fun ω ↦ ∑ k ∈ Finset.range (2 ^ h + 1),
        if (⨆ s : Icc (0 : ℝ≥0) 1, W s ω) - 2 * η h ≤ W (dy h k) ω then (1 : ℝ≥0∞) else 0 := by
      funext ω
      simp only [hcnt, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
    rw [e]
    exact Finset.measurable_sum _ fun k _ ↦ Measurable.ite
      (measurableSet_le (hMm.sub_const _) (hWm _)) measurable_const measurable_const
  have hcnt_le : ∀ h, ∫⁻ ω, cnt h ω ∂P ≤
      ENNReal.ofReal (2 + 8 * √2 / π * 2 ^ h * (2 * η h) ^ 2) := by
    intro h
    have := (measure_rise_and_near_max_le hB hWm hWc (η := 2 * η h)
      (mul_nonneg zero_le_two (Real.sqrt_nonneg _))).2.2 (2 ^ h) (by positivity)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  have hpt : ∀ ω, ((brownianMaxAlgorithm ε).countQueries (pathOracle (W · ω)) : ℝ≥0∞) ≤
      (3 + ∑ h ∈ Finset.Ico 1 H, 2 * cnt h ω) + Bad.indicator (fun _ ↦ (2 : ℝ≥0∞) ^ H) ω := by
    intro ω
    refine (countQueries_le (W · ω) (hWc ω) ε).trans_eq ?_
    congr 1
    split_ifs with hG
    · rw [Set.indicator_of_notMem (by simpa [hBad] using hG)]
    · rw [Set.indicator_of_mem (by simpa [hBad] using hG)]
  have hmeas : Measurable fun ω ↦ 3 + ∑ h ∈ Finset.Ico 1 H, 2 * cnt h ω :=
    measurable_const.add (Finset.measurable_sum _ fun h _ ↦ (hcntm h).const_mul _)
  calc ∫⁻ ω, ((brownianMaxAlgorithm ε).countQueries (pathOracle (W · ω)) : ℝ≥0∞) ∂P
      ≤ ∫⁻ ω, ((3 + ∑ h ∈ Finset.Ico 1 H, 2 * cnt h ω) +
          Bad.indicator (fun _ ↦ (2 : ℝ≥0∞) ^ H) ω) ∂P := lintegral_mono hpt
    _ = (3 + ∑ h ∈ Finset.Ico 1 H, 2 * ∫⁻ ω, cnt h ω ∂P) +
          ∫⁻ ω, Bad.indicator (fun _ ↦ (2 : ℝ≥0∞) ^ H) ω ∂P := by
        rw [lintegral_add_left hmeas, lintegral_add_left measurable_const, lintegral_const,
          measure_univ, mul_one, lintegral_finsetSum _ fun h _ ↦ (hcntm h).const_mul _]
        congr 2
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [lintegral_const_mul _ (hcntm h)]
    _ ≤ (3 + ∑ h ∈ Finset.Ico 1 H,
          2 * ENNReal.ofReal (2 + 8 * √2 / π * 2 ^ h * (2 * η h) ^ 2)) +
          (2 : ℝ≥0∞) ^ H * ENNReal.ofReal (ε ^ 5 / 30) := by
        gcongr with h hh
        · exact hcnt_le h
        · exact (lintegral_indicator_const_le _ _).trans (by gcongr)
    _ = ENNReal.ofReal (3 + ∑ h ∈ Finset.Ico 1 H,
          2 * (2 + 8 * √2 / π * 2 ^ h * (2 * η h) ^ 2) + 2 ^ H * (ε ^ 5 / 30)) := by
        have hnn : ∀ h, 0 ≤ 2 + 8 * √2 / π * 2 ^ h * (2 * η h) ^ 2 := fun h ↦ by positivity
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by norm_num) (Finset.sum_nonneg fun h _ ↦ by positivity),
          ENNReal.ofReal_sum_of_nonneg fun h _ ↦ by positivity,
          ENNReal.ofReal_mul (by positivity)]
        congr 1
        · congr 1
          · simp
          · refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [ENNReal.ofReal_mul (by norm_num)]
            simp
        · simp
    _ ≤ ENNReal.ofReal (100000 * Real.log (1 / ε) ^ 2) :=
        ENNReal.ofReal_le_ofReal (final_bound hε0 hε1)

end Cslib.MachineLearning.OptimisticOptimization
