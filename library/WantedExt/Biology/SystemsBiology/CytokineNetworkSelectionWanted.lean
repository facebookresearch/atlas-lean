/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.PrunedAICSearch
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.NormNum

/-!
# Exact AIC selection of a cytokine interaction network

The features are candidate signed cytokine edges. The search takes their fitted full-model
weights and the optimized deviance `D` as inputs. Nesting makes `D` antitone
(`NestedModel.antitone_of_fitted_logLikelihood`). By `NestedModel.aic_le_iff`, a candidate
beats or ties the incumbent exactly when its deviance does not exceed the cutoff at its size.
`NestedModel.exists_exchange` gives the representation used in `NestedModel.exchangePool`:
remove some initial edges and replace them by equally many edges from outside the initial set.

Unlike `NestedModel.selectNonempty`, the roadmap's search starts with the full network as
incumbent and keeps the top-weight initial set fixed throughout each size pass.
-/

@[expose] public section

namespace NestedModel

open scoped NNReal

variable {E : Type*}

/-- For any real deviance function $D$, replacing $B$ by a network of strictly smaller
AIC lowers the threshold $D(B) + 2(|B| - n)$ for each natural size $n$, even when $n$ is
larger than either network. The subtraction is in the reals.

Source: ATLAS roadmap, *Exact AIC network selection by pruning nested cytokine models*
(Expansion, threshold change). -/
theorem_wanted cutoff_lt_of_aic_lt (D : Finset E → ℝ) (B' B : Finset E) :
    aic D B' < aic D B → ∀ n, cutoff D B' n < cutoff D B n

variable [inst : DecidableEq E]

/-- **Pruning as the incumbent improves.** Let `D` be antitone on the subsets of `O`.
For an initial set $I$ of size $n$ and incumbent $B$, suppose $T$ is a nonempty subset of $I$
with $D(O \setminus T) \ge D(B) + 2(|B| - n)$. At any incumbent $B'$ with no larger AIC,
every subset of $O \setminus T$, of any size, has deviance at least $D(B') + 2(|B'| - n)$,
and every superset of $T$ inside $I$ is essential for $B'$. Taking $B'=B$ gives the two
fixed-incumbent pruning rules (`Essential.cutoff_le` and `Essential.of_superset`).

Source: ATLAS roadmap, *Exact AIC network selection by pruning nested cytokine models*
(Pruning lemmas 1–2 and Expansion, threshold change). The page cites J. E. Jansen et al.,
*A method for the inference of cytokine interaction networks*, PLoS Computational Biology
18(6), e1010112 (2022), Definition 4 and Lemmas 1–2 (not read; unverified). -/
theorem_wanted Essential.pruning_of_aic_le (D : Finset E → ℝ) (O I B B' T : Finset E) :
    AntitoneOn D (Set.Iic O) → Essential D O I B T → aic D B' ≤ aic D B →
      (∀ W ⊆ O \ T, cutoff D B' I.card ≤ D W) ∧
      (∀ U, T ⊆ U → U ⊆ I → Essential D O I B' U)

/-- Recheck the block of candidate `W` against the current incumbent `B`. Its removal set
`I \ W` contains every subset of the initial network `I` that `W` avoids. Skip an essential
block; otherwise replace `B` only on a strict AIC improvement. -/
noncomputable def prunedUpdate (D : Finset E → ℝ) (O I B W : Finset E) : Finset E := by
  classical
  exact if Essential D O I B (I \ W) then B else minOn (aic D) B W

/-- Start at the full network `O`. Visit sizes from one through `O.card - 1`, taking the
first `n` edges in decreasing order of fitted weight at size `n` (ties in `O.toList` order).
Form only the exchanges surviving the initial pruning at that size, then recheck each against
the running incumbent. The empty network is not a candidate in these passes. -/
noncomputable def selectFromFull (D : Finset E → ℝ) (O : Finset E) (weight : E → ℝ≥0) :
    Finset E :=
  let ranked := O.toList.mergeSort fun e f => decide (weight f ≤ weight e)
  (List.range' 1 (O.card - 1)).foldl (fun B n =>
    let I := (ranked.take n).toFinset
    (exchangePool D O I B).toList.foldl (prunedUpdate D O I) B) O

/-- **Exact AIC network selection by pruning nested cytokine models.** Let `O` be the finite
set of candidate edges, with nonnegative full-model weights, and suppose deviance `D` cannot
increase when adding edges within `O`. Score a network `W` by `D W + 2 * W.card`.
For nonempty `O`, the pruned search starting at `O` returns a nonempty subset of minimum
score among all nonempty subsets. Comparing its result with the empty network, of score
`D ∅`, gives a minimum among all subsets, even for empty `O`. A tie retains the incumbent.

Source: ATLAS roadmap, *Exact AIC network selection by pruning nested cytokine models*
(Pruning lemmas, final paragraph). The full-network start and separate empty comparison
follow the roadmap. It cites J. E. Jansen et al., *A method for the inference of cytokine
interaction networks*, PLoS Computational Biology 18(6), e1010112 (2022), Remark 3 and
Procedure Ω (not read; unverified). -/
theorem_wanted selectFromFull_spec (D : Finset E → ℝ) (O : Finset E) (weight : E → ℝ≥0) :
    AntitoneOn D (Set.Iic O) →
      let Z := selectFromFull D O weight
      let A := minOn (aic D) Z ∅
      (O.Nonempty → Z.Nonempty ∧ Z ⊆ O ∧ ∀ W ⊆ O, W.Nonempty → aic D Z ≤ aic D W) ∧
      aic D ∅ = D ∅ ∧ A ⊆ O ∧ ∀ W ⊆ O, aic D A ≤ aic D W

-- No edges: the only possible output is the empty model.
example (D : Finset E → ℝ) (weight : E → ℝ≥0) : selectFromFull D ∅ weight = ∅ := by
  simp [selectFromFull]

-- One edge with no fit improvement: only the separate comparison can remove it.
example (weight : E → ℝ≥0) (e : E) :
    let D := fun _ : Finset E => (0 : ℝ)
    let Z := selectFromFull D {e} weight
    Z = {e} ∧ minOn (aic D) Z ∅ = ∅ := by
  constructor
  · simp [selectFromFull]
  · apply minOn_eq_right_of_lt
    norm_num [selectFromFull, aic]

-- A singleton beats the full network. Once the other singleton is incumbent, the same
-- removal has deviance exactly at the new threshold and the update skips the tie.
example :
    let D := fun _ : Finset Bool => (0 : ℝ)
    let O : Finset Bool := {false, true}
    let I : Finset Bool := {false}
    ¬ Essential D O I O I ∧ prunedUpdate D O I O {true} = {true} ∧
      Essential D O I I I ∧ prunedUpdate D O I I {true} = I := by
  norm_num [prunedUpdate, Essential, cutoff]
  apply minOn_eq_right_of_lt
  norm_num [aic]

end NestedModel
