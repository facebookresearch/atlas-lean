/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.PairHMM

/-!
# Context-dependent pair hidden Markov models

A context-dependent pair HMM (Arribas-Gil and Matias, arXiv:1107.2798, 2011, Section 2) emits two
sequences over a finite alphabet along a hidden lattice path. The steps of the path are the
states `M` (an aligned pair), `X` (a letter of the first sequence against a gap) and `Y` (a
letter of the second sequence against a gap) of `PairState`, and they form a Markov chain with
transition matrix `π` started from its stationary law. Given the path, a column in state `X`
emits a letter with law `f`, a column in state `Y` a letter with law `g`, a match column that
follows another match column emits a pair `(a, b)` with weight `h̃ (a, b | c, d)` depending on
the previous pair `(c, d)`, and any other match column emits with weight `h a b`. Without the
context kernel `h̃` this is the classical pair HMM (`PairHMM`).

`ContextPairHMM` stores the weights, and `ContextPairHMM.toAutomaton` reads an alignment column
by column with the previous column as control state, so that the recursions of `PairHMM.lean`
(`AlignmentAutomaton.sumDP`) compute the criterion `Q_θ(xs, ys)` of the source: the total joint
weight of the sequences and all alignments of them (`ContextPairHMM.likelihood_eq_sum`). The
first column of an alignment is weighted by the start law and the context-free emissions.

`ContextPairHMM.Param` is the parameter `θ = (π, f, g, h, h̃)` of the source; its model
`Param.toHMM` starts the path chain from the Markov chain tree formula `PairState.stationaryDist
π`, which is the stationary law of `π` when the rows of `π` sum to `1` and all transitions are
positive (`PairState.eq_stationaryDist`). `Param.criterion` is `w_{n,m}(θ) = log Q_θ(xs, ys)`, and
`Param.pathCriterion` is `w_t(θ)`, the criterion of the two rows of the alignment
`pathAlignment e x y t` read by the first `t` steps `e` of a path from letter sequences `x`, `y`.

## Main results

* `ContextPairHMM.likelihood_eq_sum`: the first-column recursion computes the sum of the joint
  weights of all alignments; `ContextPairHMM.likelihood_eq_toPairHMM`: when `h̃ (a, b | c, d)`
  is `h a b` for all letters the criterion is that of the classical pair HMM.
* `PairState.stationaryDist_mul`, `PairState.stationaryDist_sum`,
  `PairState.eq_stationaryDist`: the tree formula satisfies the stationarity equations of every
  3-state transition matrix whose rows sum to `1`, has total mass `1` when the tree weights do
  not sum to `0`, and is the only stationary probability vector when all transitions are
  positive.
* `ContextPairHMM.likelihood_append_ge`, `ContextPairHMM.Param.criterion_append_ge`: concatenating
  alignments of consecutive blocks bounds the criterion of the concatenated sequences from
  below: `2 log δ + w(x₁, y₁) + w(x₂, y₂) ≤ w(x₁ ++ x₂, y₁ ++ y₂)` when all coordinates of `θ`
  are at least `δ > 0` and the rows of `π` and the laws `f`, `g`, `h`, `h̃ (·, · | c, d)` have
  total mass `1` (`Param.IsStochastic`).
* `ContextPairHMM.likelihood_le`: if both models have nonnegative weights, `0 ≤ ηs`, `0 ≤ η`,
  and every weight of the second is at most `exp η` times the corresponding weight of the first
  (`exp ηs` for the start weights), then the criterion of the second is at most
  `exp (ηs + 2 (|xs| + |ys|) η)` times that of the first.
* `ContextPairHMM.Param.abs_pathCriterion_div_sub_le`,
  `ContextPairHMM.Param.uniformEquicontinuous_pathCriterion`: part iii) of the consistency
  theorem of the source. For parameters whose coordinates are at least `δ > 0` and differ by at
  most `ρ`, `|t⁻¹ w_t(θ) - t⁻¹ w_t(θ')| ≤ 8 ρ / δ` for every `t ≥ 1`, every path and every
  letter sequences, so the family `t⁻¹ w_t` is uniformly equicontinuous on `Θ_δ`.

The convergence and identifiability parts of the consistency theorem and its corollary are
stated in `WantedExt.Biology.ComputationalBiology.ContextPairHMMConsistencyWanted`.

## References

* A. Arribas-Gil and C. Matias, *A context dependent pair hidden Markov model for statistical
  alignment*, arXiv:1107.2798 (2011), Sections 2 and 3.
* A. Arribas-Gil, E. Gassiat and C. Matias, *Parameter estimation in pair-hidden Markov
  models*, Scand. J. Statist. 33 (2006), 651–671; arXiv:math/0509280v2, Section 3.3 (the
  equicontinuity lemma, whose proof the bound here follows).
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.HMM

open Cslib.Algorithms.Lean

/-! ## The stationary law of the path chain -/

namespace PairState

/-- The Markov chain tree weights of a transition matrix `π` on the three states: for each
state `s`, the sum, over the three spanning trees of the states directed into `s`, of the
product of the transitions on their two edges. -/
def treeWeight (π : PairState → PairState → ℝ) : PairState → ℝ
  | .M => π .X .M * π .Y .M + π .X .Y * π .Y .M + π .Y .X * π .X .M
  | .X => π .M .X * π .Y .X + π .M .Y * π .Y .X + π .Y .M * π .M .X
  | .Y => π .M .Y * π .X .Y + π .M .X * π .X .Y + π .X .M * π .M .Y

/-- The sum `treeWeight π .M + treeWeight π .X + treeWeight π .Y` of the tree weights. -/
def treeTotal (π : PairState → PairState → ℝ) : ℝ :=
  treeWeight π .M + treeWeight π .X + treeWeight π .Y

/-- The tree weights of `π` divided by their sum: `stationaryDist π s = treeWeight π s /
treeTotal π`. -/
noncomputable def stationaryDist (π : PairState → PairState → ℝ) (s : PairState) : ℝ :=
  treeWeight π s / treeTotal π

private theorem treeWeight_pos {π : PairState → PairState → ℝ} (hπ : ∀ s t, 0 < π s t)
    (s : PairState) : 0 < treeWeight π s := by
  cases s <;> simp only [treeWeight] <;>
    exact add_pos (add_pos (mul_pos (hπ _ _) (hπ _ _)) (mul_pos (hπ _ _) (hπ _ _)))
      (mul_pos (hπ _ _) (hπ _ _))

/-- If every transition `π s t` is positive, then the sum `treeTotal π` of the three tree weights
is positive. -/
theorem treeTotal_pos {π : PairState → PairState → ℝ} (hπ : ∀ s t, 0 < π s t) :
    0 < treeTotal π :=
  add_pos (add_pos (treeWeight_pos hπ _) (treeWeight_pos hπ _)) (treeWeight_pos hπ _)

/-- If every transition `π s t` is positive, then `stationaryDist π s` is positive for every
state `s`. -/
theorem stationaryDist_pos {π : PairState → PairState → ℝ} (hπ : ∀ s t, 0 < π s t)
    (s : PairState) : 0 < stationaryDist π s :=
  div_pos (treeWeight_pos hπ s) (treeTotal_pos hπ)

/-- If the tree weights of `π` do not sum to `0`, then the three values of
`stationaryDist π` sum to `1`. -/
theorem stationaryDist_sum {π : PairState → PairState → ℝ} (hπ : treeTotal π ≠ 0) :
    stationaryDist π .M + stationaryDist π .X + stationaryDist π .Y = 1 := by
  simp only [stationaryDist]
  rw [← add_div, ← add_div, div_eq_one_iff_eq hπ]
  rfl

/-- **The tree formula is stationary** (the Markov chain tree theorem on three states): if
every row of `π` sums to `1`, then for every state `t`,
`μ .M * π .M t + μ .X * π .X t + μ .Y * π .Y t = μ t` with `μ = stationaryDist π`. -/
theorem stationaryDist_mul {π : PairState → PairState → ℝ}
    (hrow : ∀ s, π s .M + π s .X + π s .Y = 1) (t : PairState) :
    stationaryDist π .M * π .M t + stationaryDist π .X * π .X t +
      stationaryDist π .Y * π .Y t = stationaryDist π t := by
  simp only [stationaryDist, div_mul_eq_mul_div, ← add_div]
  congr 1
  have hM := hrow .M; have hX := hrow .X; have hY := hrow .Y
  cases t <;> simp only [treeWeight]
  · linear_combination (π .X .M * π .Y .M + π .X .Y * π .Y .M + π .Y .X * π .X .M) * hM
  · linear_combination (π .M .X * π .Y .X + π .M .Y * π .Y .X + π .Y .M * π .M .X) * hX
  · linear_combination (π .M .Y * π .X .Y + π .M .X * π .X .Y + π .X .M * π .M .Y) * hY

/-- **The stationary law is unique for positive transitions**: if every transition `π s t` is
positive, every row of `π` sums to `1`, and `ν` satisfies
`ν .M * π .M t + ν .X * π .X t + ν .Y * π .Y t = ν t` for every state `t` and
`ν .M + ν .X + ν .Y = 1`, then `ν s = stationaryDist π s` for every state `s`. -/
theorem eq_stationaryDist {π : PairState → PairState → ℝ} (hπ : ∀ s t, 0 < π s t)
    (hrow : ∀ s, π s .M + π s .X + π s .Y = 1) {ν : PairState → ℝ}
    (hν : ∀ t, ν .M * π .M t + ν .X * π .X t + ν .Y * π .Y t = ν t)
    (hsum : ν .M + ν .X + ν .Y = 1) (s : PairState) : ν s = stationaryDist π s := by
  have hS := (treeTotal_pos hπ).ne'
  have rX : -π .M .X * ν .M + (π .X .M + π .X .Y) * ν .X - π .Y .X * ν .Y = 0 := by
    linear_combination -hν .X + ν .X * hrow .X
  have rY : -π .M .Y * ν .M - π .X .Y * ν .X + (π .Y .M + π .Y .X) * ν .Y = 0 := by
    linear_combination -hν .Y + ν .Y * hrow .Y
  rw [stationaryDist, eq_div_iff hS]
  cases s <;> simp only [treeTotal, treeWeight]
  · linear_combination (-π .Y .X - (π .X .M + π .X .Y)) * rY - (π .Y .M + π .Y .X + π .X .Y) * rX
      + (π .X .M * π .Y .M + π .X .Y * π .Y .M + π .Y .X * π .X .M) * hsum
  · linear_combination (π .Y .X - π .M .X) * rY + (π .Y .M + π .Y .X + π .M .Y) * rX
      + (π .M .X * π .Y .X + π .M .Y * π .Y .X + π .Y .M * π .M .X) * hsum
  · linear_combination (π .X .M + π .X .Y + π .M .X) * rY + (π .X .Y - π .M .Y) * rX
      + (π .M .Y * π .X .Y + π .M .X * π .X .Y + π .X .M * π .M .Y) * hsum

private theorem treeWeight_le {π π' : PairState → PairState → ℝ} {η : ℝ}
    (h0 : ∀ s t, 0 ≤ π' s t) (hle : ∀ s t, π' s t ≤ Real.exp η * π s t) (s : PairState) :
    treeWeight π' s ≤ Real.exp (2 * η) * treeWeight π s := by
  have e : Real.exp (2 * η) = Real.exp η * Real.exp η := by rw [← Real.exp_add]; ring_nf
  have key : ∀ a b c d : PairState, π' a b * π' c d ≤ Real.exp (2 * η) * (π a b * π c d) := by
    intro a b c d
    rw [e, mul_mul_mul_comm]
    exact mul_le_mul (hle a b) (hle c d) (h0 c d) ((h0 a b).trans (hle a b))
  cases s <;> simp only [treeWeight] <;> nlinarith [key .X .M .Y .M, key .X .Y .Y .M,
    key .Y .X .X .M, key .M .X .Y .X, key .M .Y .Y .X, key .Y .M .M .X, key .M .Y .X .Y,
    key .M .X .X .Y, key .X .M .M .Y]

/-- **The stationary law under close transitions**: if all transitions of `π` and `π'` are
positive and `π' s t ≤ exp η * π s t` and `π s t ≤ exp η * π' s t` for all states, then
`stationaryDist π' s ≤ exp (4 * η) * stationaryDist π s` for every state `s`. -/
theorem stationaryDist_le {π π' : PairState → PairState → ℝ} {η : ℝ} (hπ : ∀ s t, 0 < π s t)
    (hπ' : ∀ s t, 0 < π' s t) (hle : ∀ s t, π' s t ≤ Real.exp η * π s t)
    (hge : ∀ s t, π s t ≤ Real.exp η * π' s t) (s : PairState) :
    stationaryDist π' s ≤ Real.exp (4 * η) * stationaryDist π s := by
  have hT := treeTotal_pos hπ
  have hT' := treeTotal_pos hπ'
  have hw := treeWeight_le (fun a b => (hπ' a b).le) hle s
  have hS : treeTotal π ≤ Real.exp (2 * η) * treeTotal π' := by
    have := treeWeight_le (fun a b => (hπ a b).le) hge
    unfold treeTotal; nlinarith [this .M, this .X, this .Y]
  have e : Real.exp (4 * η) = Real.exp (2 * η) * Real.exp (2 * η) := by
    rw [← Real.exp_add]; ring_nf
  rw [stationaryDist, stationaryDist, mul_div_assoc', div_le_div_iff₀ hT' hT]
  have hw0 := (treeWeight_pos hπ s).le
  calc treeWeight π' s * treeTotal π
      ≤ (Real.exp (2 * η) * treeWeight π s) * (Real.exp (2 * η) * treeTotal π') :=
        mul_le_mul hw hS hT.le (by positivity)
    _ = Real.exp (4 * η) * treeWeight π s * treeTotal π' := by rw [e]; ring

/-- If every transition `π s t` is positive, then `stationaryDist π s ≤ 1` for every
state `s`. -/
theorem stationaryDist_le_one {π : PairState → PairState → ℝ} (hπ : ∀ s t, 0 < π s t)
    (s : PairState) : stationaryDist π s ≤ 1 := by
  rw [stationaryDist, div_le_one (treeTotal_pos hπ)]
  have := treeWeight_pos hπ
  cases s <;> simp only [treeTotal] <;> linarith [this .M, this .X, this .Y]

end PairState

/-- A context-dependent pair HMM over the alphabet `α` with weights in `R` (Arribas-Gil and
Matias 2011, Section 2): the weights `start s` of the first state of the hidden path and
`trans s t` of a step from `s` to `t`, the weight `emitM a b` (the source's `h a b`) of a match
column `(a, b)` that is the first column or follows a gap column, the weight
`emitCtx a b c d` (the source's `h̃ (a, b | c, d)`) of a match column `(a, b)` that follows the
match column `(c, d)`, and the weights `emitX a` (`f a`) and `emitY b` (`g b`) of gap columns. -/
structure ContextPairHMM (α R : Type*) where
  /-- The weight of the state of the first column. -/
  start : PairState → R
  /-- The weight of a step of the hidden path from the first state to the second. -/
  trans : PairState → PairState → R
  /-- The emission weight `h a b` of a match column `(a, b)` without a preceding match. -/
  emitM : α → α → R
  /-- The emission weight `h̃ (a, b | c, d)` of a match column `(a, b)` after the match column
  `(c, d)`. -/
  emitCtx : α → α → α → α → R
  /-- The emission weight `f a` of a column `(a, -)`. -/
  emitX : α → R
  /-- The emission weight `g b` of a column `(-, b)`. -/
  emitY : α → R

namespace ContextPairHMM

variable {α R : Type*}

section Semiring

variable [Semiring R] (h : ContextPairHMM α R)

/-- The emission weight of a match column `(a, b)` after the previous column `p` (`none` before
the first column): `emitCtx a b c d` when `p` is the match column `(c, d)`, and `emitM a b`
otherwise. -/
def matchEmit : Option (Option α × Option α) → α → α → R
  | some (some c, some d) => fun a b => h.emitCtx a b c d
  | some (some _, none) => h.emitM
  | some (none, some _) => h.emitM
  | some (none, none) => h.emitM
  | none => h.emitM

/-- The emission weight of a column after the previous column `p` (`none` before the first
column): `matchEmit p a b` for `(a, b)`, `emitX a` for `(a, -)`, `emitY b` for `(-, b)`, and `0`
for the invalid column with two gaps. -/
def emit (p : Option (Option α × Option α)) : Option α × Option α → R
  | (some a, some b) => h.matchEmit p a b
  | (some a, none) => h.emitX a
  | (none, some b) => h.emitY b
  | (none, none) => 0

/-- The path weight of entering a state after the previous column `p`: `start` before the first
column (`p = none`), and `trans (colState p')` after the column `p = some p'`. -/
def stepWeight : Option (Option α × Option α) → PairState → R
  | none => h.start
  | some p => h.trans (colState p)

/-- The model as an alignment automaton whose control state is the previous column (`none` at
the beginning): reading the column `c` after `p` has weight
`stepWeight p (colState c) * emit p c` and moves to `some c`, and every final weight is `1`. -/
def toAutomaton : AlignmentAutomaton (Option (Option α × Option α)) α α R where
  weight p c := h.stepWeight p (colState c) * h.emit p c
  next _ c := some c
  final _ := 1

/-- The joint weight of an alignment `A` and the sequences it aligns: the weight of `A` read by
`toAutomaton` from the beginning, that is, the product over the columns of `A` of the path
weight of the column's state (`start` for the first column, `trans` from the previous column's
state otherwise) and of the column's emission weight `emit`. -/
def alignProb (A : Alignment α) : R := h.toAutomaton.alignWeight none A

/-- The criterion `Q_θ(xs, ys)` of the source: the first-column recursion `sumDP` of
`toAutomaton` from the beginning on `xs` and `ys`. -/
def likelihood (xs ys : List α) : R := h.toAutomaton.sumDP none xs ys

/-- **The recursion computes the criterion as a sum over alignments**: for weights in any
semiring, `likelihood xs ys` is the sum over all alignments `A` of `xs` and `ys` of the joint
weight `alignProb A`. -/
theorem likelihood_eq_sum (xs ys : List α) :
    h.likelihood xs ys = ((alignments xs ys).map h.alignProb).sum := by
  rw [likelihood, AlignmentAutomaton.sumDP_eq_sum, alignmentsOf_eq_alignments]
  rfl

/-- The classical pair HMM with the same start, transition and emission weights `emitM`,
`emitX`, `emitY`, and with weight `1` for every transition into the end state. -/
def toPairHMM : PairHMM α R where
  start := h.start
  startStop := 1
  trans := h.trans
  stop _ := 1
  emitM := h.emitM
  emitX := h.emitX
  emitY := h.emitY

private theorem alignWeight_eq_toPairHMM (hctx : ∀ a b c d, h.emitCtx a b c d = h.emitM a b) :
    ∀ (A : Alignment α) (p : Option (Option α × Option α)),
      h.toAutomaton.alignWeight p A = h.toPairHMM.toAutomaton.alignWeight (p.map colState) A
  | [], p => by
      rcases p with _ | p <;> rfl
  | c :: A, p => by
      simp only [AlignmentAutomaton.alignWeight]
      rw [show h.toAutomaton.next p c = some c from rfl,
        show h.toPairHMM.toAutomaton.next (p.map colState) c = some (colState c) from rfl,
        alignWeight_eq_toPairHMM hctx A (some c)]
      congr 1
      rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
        simp [toAutomaton, PairHMM.toAutomaton, stepWeight, emit, matchEmit, toPairHMM,
          PairHMM.emitCol, hctx]

/-- **Without context the model is a classical pair HMM**: if `emitCtx a b c d = emitM a b` for
all letters `a`, `b`, `c`, `d`, then `likelihood xs ys` is the total weight
`toPairHMM.likelihood xs ys` of the classical pair HMM `toPairHMM`, for all sequences. -/
theorem likelihood_eq_toPairHMM (hctx : ∀ a b c d, h.emitCtx a b c d = h.emitM a b)
    (xs ys : List α) : h.likelihood xs ys = h.toPairHMM.likelihood xs ys := by
  rw [likelihood_eq_sum, PairHMM.likelihood_eq_sum]
  congr 1
  refine List.map_congr_left fun A _ => ?_
  exact alignWeight_eq_toPairHMM h hctx A none

/-- **The weight of a concatenation factorizes**: for all lists of columns `A`, `B` and every
control state `p`, the weight of `A ++ B` read from `p` is the weight of `A` read from `p` times
the weight of `B` read from the control state `A.foldl toAutomaton.next p` reached after `A`
(the final weights are `1`). -/
theorem alignWeight_append :
    ∀ (A B : Alignment α) (p : Option (Option α × Option α)),
      h.toAutomaton.alignWeight p (A ++ B) =
        h.toAutomaton.alignWeight p A * h.toAutomaton.alignWeight (A.foldl h.toAutomaton.next p) B
  | [], B, p => by simp [AlignmentAutomaton.alignWeight, toAutomaton]
  | c :: A, B, p => by
      simp only [List.cons_append, AlignmentAutomaton.alignWeight, List.foldl_cons]
      rw [alignWeight_append A B, mul_assoc]

end Semiring

section Real

variable (h : ContextPairHMM α ℝ)

/-- All weights of the model are nonnegative. -/
structure Nonneg : Prop where
  /-- The start weights are nonnegative. -/
  start : ∀ s, 0 ≤ h.start s
  /-- The transition weights are nonnegative. -/
  trans : ∀ s t, 0 ≤ h.trans s t
  /-- The weights `h a b` are nonnegative. -/
  emitM : ∀ a b, 0 ≤ h.emitM a b
  /-- The weights `h̃ (a, b | c, d)` are nonnegative. -/
  emitCtx : ∀ a b c d, 0 ≤ h.emitCtx a b c d
  /-- The weights `f a` are nonnegative. -/
  emitX : ∀ a, 0 ≤ h.emitX a
  /-- The weights `g b` are nonnegative. -/
  emitY : ∀ b, 0 ≤ h.emitY b

/-- All weights of the model are positive. -/
structure Pos : Prop where
  /-- The start weights are positive. -/
  start : ∀ s, 0 < h.start s
  /-- The transition weights are positive. -/
  trans : ∀ s t, 0 < h.trans s t
  /-- The weights `h a b` are positive. -/
  emitM : ∀ a b, 0 < h.emitM a b
  /-- The weights `h̃ (a, b | c, d)` are positive. -/
  emitCtx : ∀ a b c d, 0 < h.emitCtx a b c d
  /-- The weights `f a` are positive. -/
  emitX : ∀ a, 0 < h.emitX a
  /-- The weights `g b` are positive. -/
  emitY : ∀ b, 0 < h.emitY b

variable {h}

/-- A model with positive weights has nonnegative weights. -/
theorem Pos.nonneg (hp : h.Pos) : h.Nonneg where
  start s := (hp.start s).le
  trans s t := (hp.trans s t).le
  emitM a b := (hp.emitM a b).le
  emitCtx a b c d := (hp.emitCtx a b c d).le
  emitX a := (hp.emitX a).le
  emitY b := (hp.emitY b).le

private theorem weight_nonneg (hn : h.Nonneg) (p : Option (Option α × Option α))
    (c : Option α × Option α) : 0 ≤ h.toAutomaton.weight p c := by
  refine mul_nonneg ?_ ?_
  · rcases p with _ | p
    exacts [hn.start _, hn.trans _ _]
  · rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
      simp [emit, matchEmit, hn.emitM, hn.emitCtx, hn.emitX, hn.emitY]

private theorem weight_pos (hp : h.Pos) (p : Option (Option α × Option α))
    (c : Option α × Option α) (hc : c ≠ (none, none)) : 0 < h.toAutomaton.weight p c := by
  refine mul_pos ?_ ?_
  · rcases p with _ | p
    exacts [hp.start _, hp.trans _ _]
  · rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
      simp_all [emit, matchEmit, hp.emitM, hp.emitCtx, hp.emitX, hp.emitY]

/-- With nonnegative weights (`h.Nonneg`), the weight `toAutomaton.alignWeight p A` of every
list of columns `A` read from every control state `p` is nonnegative. -/
theorem alignWeight_nonneg (hn : h.Nonneg) :
    ∀ (A : Alignment α) (p : Option (Option α × Option α)),
      0 ≤ h.toAutomaton.alignWeight p A
  | [], _ => zero_le_one
  | c :: A, p => mul_nonneg (weight_nonneg hn p c) (alignWeight_nonneg hn A _)

/-- With positive weights (`h.Pos`), the weight `toAutomaton.alignWeight p A` of a list of
columns `A` none of which is `(none, none)` is positive, from every control state `p`. -/
theorem alignWeight_pos (hp : h.Pos) :
    ∀ (A : Alignment α), (∀ c ∈ A, c ≠ (none, none)) → ∀ p : Option (Option α × Option α),
      0 < h.toAutomaton.alignWeight p A
  | [], _, _ => zero_lt_one
  | c :: A, hA, p => mul_pos (weight_pos hp p c (hA c List.mem_cons_self))
      (alignWeight_pos hp A (fun c' hc' => hA c' (List.mem_cons_of_mem _ hc')) _)

private theorem length_le_of_isAlignment :
    ∀ {A : Alignment α} {xs ys : List α}, IsAlignment A xs ys →
      A.length ≤ xs.length + ys.length
  | [], _, _, _ => Nat.zero_le _
  | (none, none) :: _, _, _, hA => absurd rfl (hA.1 _ List.mem_cons_self)
  | (some a, some b) :: A, _, _, ⟨h1, rfl, rfl⟩ => by
      have := length_le_of_isAlignment (A := A)
        ⟨fun c hc => h1 c (List.mem_cons_of_mem _ hc), rfl, rfl⟩
      simp; omega
  | (some a, none) :: A, _, _, ⟨h1, rfl, rfl⟩ => by
      have := length_le_of_isAlignment (A := A)
        ⟨fun c hc => h1 c (List.mem_cons_of_mem _ hc), rfl, rfl⟩
      simp; omega
  | (none, some b) :: A, _, _, ⟨h1, rfl, rfl⟩ => by
      have := length_le_of_isAlignment (A := A)
        ⟨fun c hc => h1 c (List.mem_cons_of_mem _ hc), rfl, rfl⟩
      simp; omega

private theorem eq_nil_of_filterMap {D : Alignment α} (hD : ∀ c ∈ D, c ≠ (none, none))
    (h1 : D.filterMap Prod.fst = []) (h2 : D.filterMap Prod.snd = []) : D = [] := by
  rcases D with _ | ⟨c, D⟩
  · rfl
  · rw [List.filterMap_eq_nil_iff] at h1 h2
    exact absurd (Prod.ext (h1 c List.mem_cons_self) (h2 c List.mem_cons_self))
      (hD c List.mem_cons_self)

private theorem append_inj {A₁ A₂ B₁ B₂ : Alignment α} {xs ys : List α}
    (hA : IsAlignment A₁ xs ys) (hB : IsAlignment B₁ xs ys) (h : A₁ ++ A₂ = B₁ ++ B₂) :
    A₁ = B₁ ∧ A₂ = B₂ := by
  rcases List.append_eq_append_iff.mp h with ⟨D, rfl, rfl⟩ | ⟨D, rfl, rfl⟩
  · have h1 : D.filterMap Prod.fst = [] := by simpa [hA.2.1] using hB.2.1
    have h2 : D.filterMap Prod.snd = [] := by simpa [hA.2.2] using hB.2.2
    have := eq_nil_of_filterMap (fun c hc => hB.1 c (List.mem_append_right _ hc)) h1 h2
    subst this; simp
  · have h1 : D.filterMap Prod.fst = [] := by simpa [hB.2.1] using hA.2.1
    have h2 : D.filterMap Prod.snd = [] := by simpa [hB.2.2] using hA.2.2
    have := eq_nil_of_filterMap (fun c hc => hA.1 c (List.mem_append_right _ hc)) h1 h2
    subst this; simp

private theorem likelihood_eq_finset_sum [DecidableEq α] (xs ys : List α) :
    h.likelihood xs ys = ∑ A ∈ (alignments xs ys).toFinset, h.alignProb A := by
  rw [likelihood_eq_sum, List.sum_toFinset _ (by
    rw [← alignmentsOf_eq_alignments]; exact nodup_alignmentsOf xs ys)]

private theorem kappa_mul_alignWeight_le (hn : h.Nonneg) {κ : ℝ} (hκ1 : κ ≤ 1)
    (hκ : ∀ p c, κ * h.toAutomaton.weight none c ≤ h.toAutomaton.weight (some p) c)
    (B : Alignment α) (q : Option (Option α × Option α)) :
    κ * h.toAutomaton.alignWeight none B ≤ h.toAutomaton.alignWeight q B := by
  rcases q with _ | p
  · exact mul_le_of_le_one_left (alignWeight_nonneg hn B none) hκ1
  · rcases B with _ | ⟨c, B⟩
    · simpa [AlignmentAutomaton.alignWeight, toAutomaton] using hκ1
    · simp only [AlignmentAutomaton.alignWeight]
      rw [show h.toAutomaton.next none c = some c from rfl,
        show h.toAutomaton.next (some p) c = some c from rfl, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hκ p c) (alignWeight_nonneg hn B _)

/-- **Concatenating alignments of consecutive blocks.** Assume nonnegative weights
(`h.Nonneg`) and a constant `κ ≤ 1` such that reading any column `c` after any column `p`
weighs at least `κ` times reading `c` at the beginning
(`κ * toAutomaton.weight none c ≤ toAutomaton.weight (some p) c`). Then for all sequences
`x₁`, `y₁`, `x₂`, `y₂`,
`κ * (likelihood x₁ y₁ * likelihood x₂ y₂) ≤ likelihood (x₁ ++ x₂) (y₁ ++ y₂)`. -/
theorem likelihood_append_ge (hn : h.Nonneg) {κ : ℝ} (hκ1 : κ ≤ 1)
    (hκ : ∀ p c, κ * h.toAutomaton.weight none c ≤ h.toAutomaton.weight (some p) c)
    (x₁ y₁ x₂ y₂ : List α) :
    κ * (h.likelihood x₁ y₁ * h.likelihood x₂ y₂) ≤ h.likelihood (x₁ ++ x₂) (y₁ ++ y₂) := by
  classical
  rw [likelihood_eq_finset_sum, likelihood_eq_finset_sum, likelihood_eq_finset_sum,
    Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
  set T₁ := (alignments x₁ y₁).toFinset
  set T₂ := (alignments x₂ y₂).toFinset
  have hinj : Set.InjOn (fun p : Alignment α × Alignment α => p.1 ++ p.2) ↑(T₁ ×ˢ T₂) := by
    rintro ⟨A₁, A₂⟩ hA ⟨B₁, B₂⟩ hB hAB
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, List.mem_toFinset, T₁, T₂,
      mem_alignments] at hA hB
    obtain ⟨h1, h2⟩ := append_inj hA.1 hB.1 hAB
    exact Prod.ext h1 h2
  calc ∑ p ∈ T₁ ×ˢ T₂, κ * (h.alignProb p.1 * h.alignProb p.2)
      ≤ ∑ p ∈ T₁ ×ˢ T₂, h.alignProb (p.1 ++ p.2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [alignProb, alignProb, alignProb, alignWeight_append]
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (kappa_mul_alignWeight_le hn hκ1 hκ _ _)
          (alignWeight_nonneg hn _ _)
    _ = ∑ A ∈ (T₁ ×ˢ T₂).image (fun p => p.1 ++ p.2), h.alignProb A :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ A ∈ (alignments (x₁ ++ x₂) (y₁ ++ y₂)).toFinset, h.alignProb A := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun A _ _ => alignWeight_nonneg hn A _
        intro A hA
        simp only [Finset.mem_image, Finset.mem_product, List.mem_toFinset, T₁, T₂,
          mem_alignments] at hA ⊢
        obtain ⟨⟨A₁, A₂⟩, ⟨hA₁, hA₂⟩, rfl⟩ := hA
        exact isAlignment_append hA₁ hA₂

/-- The model `h'` is within the factor `exp ηs` of `h` from above on the start weights, and
within the factor `exp η` from above on the transition and emission weights:
`h'.start s ≤ exp ηs * h.start s`, `h'.trans s t ≤ exp η * h.trans s t`, and likewise for
`emitM`, `emitCtx`, `emitX` and `emitY`. -/
structure LeExp (ηs η : ℝ) (h h' : ContextPairHMM α ℝ) : Prop where
  /-- The start weights of `h'` are at most `exp ηs` times those of `h`. -/
  start : ∀ s, h'.start s ≤ Real.exp ηs * h.start s
  /-- The transition weights of `h'` are at most `exp η` times those of `h`. -/
  trans : ∀ s t, h'.trans s t ≤ Real.exp η * h.trans s t
  /-- The weights `emitM` of `h'` are at most `exp η` times those of `h`. -/
  emitM : ∀ a b, h'.emitM a b ≤ Real.exp η * h.emitM a b
  /-- The weights `emitCtx` of `h'` are at most `exp η` times those of `h`. -/
  emitCtx : ∀ a b c d, h'.emitCtx a b c d ≤ Real.exp η * h.emitCtx a b c d
  /-- The weights `emitX` of `h'` are at most `exp η` times those of `h`. -/
  emitX : ∀ a, h'.emitX a ≤ Real.exp η * h.emitX a
  /-- The weights `emitY` of `h'` are at most `exp η` times those of `h`. -/
  emitY : ∀ b, h'.emitY b ≤ Real.exp η * h.emitY b

private theorem emit_le {ηs η : ℝ} {h h' : ContextPairHMM α ℝ} (H : LeExp ηs η h h')
    (p : Option (Option α × Option α)) (c : Option α × Option α) :
    h'.emit p c ≤ Real.exp η * h.emit p c := by
  rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
    simp [emit, matchEmit, H.emitM, H.emitCtx, H.emitX, H.emitY]

/-- If the weights of `h` are nonnegative (`h.Nonneg`), then every emission weight `h.emit p c`
is nonnegative. -/
theorem emit_nonneg {h : ContextPairHMM α ℝ} (hn : h.Nonneg)
    (p : Option (Option α × Option α)) (c : Option α × Option α) : 0 ≤ h.emit p c := by
  rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
    simp [emit, matchEmit, hn.emitM, hn.emitCtx, hn.emitX, hn.emitY]

private theorem weight_le_some {ηs η : ℝ} {h h' : ContextPairHMM α ℝ} (H : LeExp ηs η h h')
    (hn : h'.Nonneg) (q c : Option α × Option α) :
    h'.toAutomaton.weight (some q) c ≤ Real.exp (2 * η) * h.toAutomaton.weight (some q) c := by
  have e : Real.exp (2 * η) = Real.exp η * Real.exp η := by rw [← Real.exp_add]; ring_nf
  simp only [toAutomaton, stepWeight]
  rw [e, mul_mul_mul_comm]
  exact mul_le_mul (H.trans _ _) (emit_le H _ _) (emit_nonneg hn _ _)
    ((hn.trans _ _).trans (H.trans _ _))

private theorem weight_le_none {ηs η : ℝ} {h h' : ContextPairHMM α ℝ} (H : LeExp ηs η h h')
    (hn : h'.Nonneg) (c : Option α × Option α) :
    h'.toAutomaton.weight none c ≤ Real.exp (ηs + η) * h.toAutomaton.weight none c := by
  simp only [toAutomaton, stepWeight]
  rw [Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (H.start _) (emit_le H _ _) (emit_nonneg hn _ _)
    ((hn.start _).trans (H.start _))

private theorem alignWeight_le_some {ηs η : ℝ} {h h' : ContextPairHMM α ℝ}
    (H : LeExp ηs η h h') (hn : h'.Nonneg) :
    ∀ (A : Alignment α) (q : Option α × Option α),
      h'.toAutomaton.alignWeight (some q) A ≤
        Real.exp (2 * A.length * η) * h.toAutomaton.alignWeight (some q) A
  | [], q => by simp [AlignmentAutomaton.alignWeight, toAutomaton]
  | c :: A, q => by
      simp only [AlignmentAutomaton.alignWeight]
      rw [show h'.toAutomaton.next (some q) c = some c from rfl,
        show h.toAutomaton.next (some q) c = some c from rfl,
        show (2 * ((c :: A).length : ℝ) * η) = 2 * η + 2 * A.length * η by
          simp; ring,
        Real.exp_add, mul_mul_mul_comm]
      exact mul_le_mul (weight_le_some H hn q c) (alignWeight_le_some H hn A c)
        (alignWeight_nonneg hn A _) ((weight_nonneg hn _ _).trans (weight_le_some H hn q c))

/-- **Joint weights under close parameters.** If `h'` is within the factors `exp ηs` (start)
and `exp η` (other weights) of `h` from above (`LeExp ηs η h h'`), both models have nonnegative
weights, and `0 ≤ ηs`, `0 ≤ η`, then for every list of columns `A`,
`h'.alignProb A ≤ exp (ηs + 2 * A.length * η) * h.alignProb A`. -/
theorem alignProb_le {ηs η : ℝ} {h h' : ContextPairHMM α ℝ} (H : LeExp ηs η h h')
    (hn0 : h.Nonneg) (hn : h'.Nonneg) (hηs : 0 ≤ ηs) (hη : 0 ≤ η) (A : Alignment α) :
    h'.alignProb A ≤ Real.exp (ηs + 2 * A.length * η) * h.alignProb A := by
  rcases A with _ | ⟨c, A⟩
  · simpa [alignProb, AlignmentAutomaton.alignWeight, toAutomaton] using hηs
  · simp only [alignProb, AlignmentAutomaton.alignWeight]
    rw [show h'.toAutomaton.next none c = some c from rfl,
      show h.toAutomaton.next none c = some c from rfl]
    calc h'.toAutomaton.weight none c * h'.toAutomaton.alignWeight (some c) A
        ≤ (Real.exp (ηs + η) * h.toAutomaton.weight none c) *
            (Real.exp (2 * A.length * η) * h.toAutomaton.alignWeight (some c) A) :=
          mul_le_mul (weight_le_none H hn c) (alignWeight_le_some H hn A c)
            (alignWeight_nonneg hn A _) ((weight_nonneg hn _ _).trans (weight_le_none H hn c))
      _ = Real.exp (ηs + η + 2 * A.length * η) *
            (h.toAutomaton.weight none c * h.toAutomaton.alignWeight (some c) A) := by
          rw [Real.exp_add (ηs + η)]; ring
      _ ≤ Real.exp (ηs + 2 * ((c :: A).length : ℝ) * η) *
            (h.toAutomaton.weight none c * h.toAutomaton.alignWeight (some c) A) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) ?_
          · simp; nlinarith
          · exact mul_nonneg (weight_nonneg hn0 _ _) (alignWeight_nonneg hn0 _ _)

/-- **Criteria under close parameters.** If `h'` is within the factors `exp ηs` (start) and
`exp η` (other weights) of `h` from above (`LeExp ηs η h h'`), both models have nonnegative
weights, and `0 ≤ ηs`, `0 ≤ η`, then for all sequences `xs`, `ys`,
`h'.likelihood xs ys ≤ exp (ηs + 2 * (xs.length + ys.length) * η) * h.likelihood xs ys`. -/
theorem likelihood_le {ηs η : ℝ} {h h' : ContextPairHMM α ℝ} (H : LeExp ηs η h h')
    (hn0 : h.Nonneg) (hn : h'.Nonneg) (hηs : 0 ≤ ηs) (hη : 0 ≤ η) (xs ys : List α) :
    h'.likelihood xs ys ≤
      Real.exp (ηs + 2 * (xs.length + ys.length : ℕ) * η) * h.likelihood xs ys := by
  rw [likelihood_eq_sum, likelihood_eq_sum, ← List.sum_map_mul_left]
  refine List.sum_le_sum fun A hA => ?_
  refine (alignProb_le H hn0 hn hηs hη A).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr ?_) ?_)
  · have := length_le_of_isAlignment ((mem_alignments xs ys A).mp hA)
    have : (A.length : ℝ) ≤ (xs.length + ys.length : ℕ) := by exact_mod_cast this
    nlinarith
  · exact alignWeight_nonneg hn0 A none

/-! ## The parameter of the model -/

/-- The parameter `θ = (π, f, g, h, h̃)` of the context-dependent pair HMM (Arribas-Gil and
Matias 2011, Section 2): the transition matrix `trans` (`π`) of the path chain, the laws `f`
and `g` of letters against a gap, the law `h` of a match pair without a preceding match, and the
kernel `hCtx a b c d` (`h̃ (a, b | c, d)`) of a match pair `(a, b)` after the match pair
`(c, d)`. -/
structure Param (α : Type*) where
  /-- The transition matrix `π` of the path chain. -/
  trans : PairState → PairState → ℝ
  /-- The law `f` of a letter of the first sequence against a gap. -/
  f : α → ℝ
  /-- The law `g` of a letter of the second sequence against a gap. -/
  g : α → ℝ
  /-- The law `h` of a match pair without a preceding match. -/
  h : α → α → ℝ
  /-- The kernel `h̃ (a, b | c, d)` of a match pair `(a, b)` after the match pair `(c, d)`. -/
  hCtx : α → α → α → α → ℝ

namespace Param

variable (θ : Param α)

/-- The model of the parameter `θ`: the path chain starts from `PairState.stationaryDist θ.trans`
and moves with `θ.trans`, and the emission weights are `θ.h`, `θ.hCtx`, `θ.f` and `θ.g`. -/
noncomputable def toHMM : ContextPairHMM α ℝ where
  start := PairState.stationaryDist θ.trans
  trans := θ.trans
  emitM := θ.h
  emitCtx := θ.hCtx
  emitX := θ.f
  emitY := θ.g

/-- The criterion `w_{n,m}(θ) = log Q_θ(xs, ys)` of the source: the logarithm of
`θ.toHMM.likelihood xs ys`. -/
noncomputable def criterion (xs ys : List α) : ℝ := Real.log (θ.toHMM.likelihood xs ys)

/-- All coordinates of `θ` are positive. -/
structure Pos : Prop where
  /-- The transitions are positive. -/
  trans : ∀ s t, 0 < θ.trans s t
  /-- The values of `f` are positive. -/
  f : ∀ a, 0 < θ.f a
  /-- The values of `g` are positive. -/
  g : ∀ b, 0 < θ.g b
  /-- The values of `h` are positive. -/
  h : ∀ a b, 0 < θ.h a b
  /-- The values of `h̃` are positive. -/
  hCtx : ∀ a b c d, 0 < θ.hCtx a b c d

/-- All coordinates of `θ` are at least `δ` (the condition defining `Θ_δ` in the source). -/
structure Ge (δ : ℝ) : Prop where
  /-- The transitions are at least `δ`. -/
  trans : ∀ s t, δ ≤ θ.trans s t
  /-- The values of `f` are at least `δ`. -/
  f : ∀ a, δ ≤ θ.f a
  /-- The values of `g` are at least `δ`. -/
  g : ∀ b, δ ≤ θ.g b
  /-- The values of `h` are at least `δ`. -/
  h : ∀ a b, δ ≤ θ.h a b
  /-- The values of `h̃` are at least `δ`. -/
  hCtx : ∀ a b c d, δ ≤ θ.hCtx a b c d

/-- Each coordinate of `θ'` differs from the same coordinate of `θ` by at most `ρ` in absolute
value. -/
structure Close (ρ : ℝ) (θ' : Param α) : Prop where
  /-- The transitions differ by at most `ρ`. -/
  trans : ∀ s t, |θ'.trans s t - θ.trans s t| ≤ ρ
  /-- The values of `f` differ by at most `ρ`. -/
  f : ∀ a, |θ'.f a - θ.f a| ≤ ρ
  /-- The values of `g` differ by at most `ρ`. -/
  g : ∀ b, |θ'.g b - θ.g b| ≤ ρ
  /-- The values of `h` differ by at most `ρ`. -/
  h : ∀ a b, |θ'.h a b - θ.h a b| ≤ ρ
  /-- The values of `h̃` differ by at most `ρ`. -/
  hCtx : ∀ a b c d, |θ'.hCtx a b c d - θ.hCtx a b c d| ≤ ρ

/-- Over a finite alphabet: every row of `θ.trans` sums to `1`; `f`, `g` and `h` have total
mass `1`; and `h̃ (·, · | c, d)` has total mass `1` for every pair `(c, d)`. -/
structure IsStochastic [Fintype α] : Prop where
  /-- Every row of `π` sums to `1`. -/
  trans_sum : ∀ s, θ.trans s .M + θ.trans s .X + θ.trans s .Y = 1
  /-- `f` has total mass `1`. -/
  f_sum : ∑ a, θ.f a = 1
  /-- `g` has total mass `1`. -/
  g_sum : ∑ b, θ.g b = 1
  /-- `h` has total mass `1`. -/
  h_sum : ∑ a, ∑ b, θ.h a b = 1
  /-- Each `h̃ (·, · | c, d)` has total mass `1`. -/
  hCtx_sum : ∀ c d, ∑ a, ∑ b, θ.hCtx a b c d = 1

/-- The identifiability conditions (i)–(iii) of the source: `h a b ≠ f a * g b` for some
letters `a`, `b`; `h̃ (a, b | c, d) ≠ f a * g b` for some letters `a`, `b`, `c`, `d`; and
`h̃ (a, b | c, d) ≠ h a b` for some letters `a`, `b`, `c`, `d`. -/
structure Identifiable : Prop where
  /-- Condition (i). -/
  h_ne : ∃ a b, θ.h a b ≠ θ.f a * θ.g b
  /-- Condition (ii). -/
  hCtx_ne_prod : ∃ a b c d, θ.hCtx a b c d ≠ θ.f a * θ.g b
  /-- Condition (iii). -/
  hCtx_ne_h : ∃ a b c d, θ.hCtx a b c d ≠ θ.h a b

/-- The marginal conditions defining `Θ_marg` in the source, over a finite alphabet: the
marginals of `h` and of every `h̃ (·, · | c, d)` are `f` (first letter) and `g` (second
letter). -/
structure HasMarginals [Fintype α] : Prop where
  /-- The first marginal of `h` is `f`. -/
  h_fst : ∀ a, ∑ b, θ.h a b = θ.f a
  /-- The second marginal of `h` is `g`. -/
  h_snd : ∀ b, ∑ a, θ.h a b = θ.g b
  /-- The first marginal of every `h̃ (·, · | c, d)` is `f`. -/
  hCtx_fst : ∀ c d a, ∑ b, θ.hCtx a b c d = θ.f a
  /-- The second marginal of every `h̃ (·, · | c, d)` is `g`. -/
  hCtx_snd : ∀ c d b, ∑ a, θ.hCtx a b c d = θ.g b

/-- The mean step `E_θ(ε₁)` of the path in the lattice under the start law `μ =
PairState.stationaryDist θ.trans`: `M = (1, 1)`, `X = (1, 0)` and `Y = (0, 1)` give
`(μ .M + μ .X, μ .M + μ .Y)`. -/
noncomputable def meanStep : ℝ × ℝ :=
  (PairState.stationaryDist θ.trans .M + PairState.stationaryDist θ.trans .X,
    PairState.stationaryDist θ.trans .M + PairState.stationaryDist θ.trans .Y)

variable {θ}

/-- If all coordinates of `θ` are positive, then all weights of its model `θ.toHMM` are
positive. -/
theorem Pos.toHMM (hθ : θ.Pos) : θ.toHMM.Pos where
  start := PairState.stationaryDist_pos hθ.trans
  trans := hθ.trans
  emitM := hθ.h
  emitCtx := hθ.hCtx
  emitX := hθ.f
  emitY := hθ.g

/-- If all coordinates of `θ` are at least `δ` and `0 < δ`, then all coordinates of `θ` are
positive. -/
theorem Ge.pos {δ : ℝ} (hθ : θ.Ge δ) (hδ : 0 < δ) : θ.Pos where
  trans s t := hδ.trans_le (hθ.trans s t)
  f a := hδ.trans_le (hθ.f a)
  g b := hδ.trans_le (hθ.g b)
  h a b := hδ.trans_le (hθ.h a b)
  hCtx a b c d := hδ.trans_le (hθ.hCtx a b c d)

/-- If all coordinates of `θ` are positive, then `θ.toHMM.likelihood xs ys` is positive for all
sequences `xs`, `ys`. -/
theorem likelihood_pos (hθ : θ.Pos) (xs ys : List α) : 0 < θ.toHMM.likelihood xs ys := by
  set A : Alignment α := xs.map (fun a => (some a, none)) ++ ys.map (fun b => (none, some b))
  have hA : IsAlignment A xs ys := by
    refine ⟨?_, ?_, ?_⟩
    · intro c hc
      simp only [A, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨a, _, rfl⟩ | ⟨b, _, rfl⟩ <;> simp
    · simp [A, List.filterMap_append, List.filterMap_map]
    · simp [A, List.filterMap_append, List.filterMap_map]
  rw [likelihood_eq_sum]
  refine (alignWeight_pos hθ.toHMM A hA.1 none).trans_le ?_
  exact List.single_le_sum (fun x hx => by
    obtain ⟨B, -, rfl⟩ := List.mem_map.mp hx
    exact alignWeight_nonneg hθ.toHMM.nonneg B none) _
    (List.mem_map_of_mem ((mem_alignments xs ys A).mpr hA))

end Param

/-! ## Alignments along a path -/

/-- The number of steps among `e 0, …, e (k - 1)` that read a letter of the first sequence
(states `M` and `X`). -/
def countX (e : ℕ → PairState) (k : ℕ) : ℕ := ((List.range k).filter fun j => e j ≠ .Y).length

/-- The number of steps among `e 0, …, e (k - 1)` that read a letter of the second sequence
(states `M` and `Y`). -/
def countY (e : ℕ → PairState) (k : ℕ) : ℕ := ((List.range k).filter fun j => e j ≠ .X).length

/-- The column read by step `k` of the path `e` from the letter sequences `x` and `y`: the
next unread letters `x (countX e k)` and `y (countY e k)` for a step `M`, the letter
`x (countX e k)` against a gap for a step `X`, and the letter `y (countY e k)` against a gap for
a step `Y`. -/
def pathColumn (e : ℕ → PairState) (x y : ℕ → α) (k : ℕ) : Option α × Option α :=
  match e k with
  | .M => (some (x (countX e k)), some (y (countY e k)))
  | .X => (some (x (countX e k)), none)
  | .Y => (none, some (y (countY e k)))

/-- The alignment read by the first `t` steps of the path `e` from the letter sequences `x`
and `y`: the columns `pathColumn e x y k` for `k < t`. -/
def pathAlignment (e : ℕ → PairState) (x y : ℕ → α) (t : ℕ) : Alignment α :=
  (List.range t).map (pathColumn e x y)

/-- No column `pathColumn e x y k` read along a path is the column `(none, none)`. -/
theorem pathColumn_ne (e : ℕ → PairState) (x y : ℕ → α) (k : ℕ) :
    pathColumn e x y k ≠ (none, none) := by
  unfold pathColumn; split <;> simp

/-- The alignment `pathAlignment e x y t` read by `t` steps has `t` columns. -/
theorem length_pathAlignment (e : ℕ → PairState) (x y : ℕ → α) (t : ℕ) :
    (pathAlignment e x y t).length = t := by
  simp [pathAlignment]

/-- The first row of the alignment read by `t` steps of the path `e` is the sequence of the
first `countX e t` letters `x 0, …, x (countX e t - 1)`. -/
theorem filterMap_fst_pathAlignment (e : ℕ → PairState) (x y : ℕ → α) (t : ℕ) :
    (pathAlignment e x y t).filterMap Prod.fst = (List.range (countX e t)).map x := by
  induction t with
  | zero => simp [pathAlignment, countX]
  | succ t ih =>
      simp only [pathAlignment, countX, List.range_succ, List.map_append, List.filterMap_append,
        List.filter_append] at ih ⊢
      rw [ih]
      rcases hk : e t <;> simp [pathColumn, hk, countX, List.range_succ]

/-- The second row of the alignment read by `t` steps of the path `e` is the sequence of the
first `countY e t` letters `y 0, …, y (countY e t - 1)`. -/
theorem filterMap_snd_pathAlignment (e : ℕ → PairState) (x y : ℕ → α) (t : ℕ) :
    (pathAlignment e x y t).filterMap Prod.snd = (List.range (countY e t)).map y := by
  induction t with
  | zero => simp [pathAlignment, countY]
  | succ t ih =>
      simp only [pathAlignment, countY, List.range_succ, List.map_append, List.filterMap_append,
        List.filter_append] at ih ⊢
      rw [ih]
      rcases hk : e t <;> simp [pathColumn, hk, countY, List.range_succ]

namespace Param

/-- The criterion `w_t(θ)` of the source along a path: `θ.criterion` of the two rows of the
alignment `pathAlignment e x y t` read by the first `t` steps of the path `e` from the letter
sequences `x` and `y`. -/
noncomputable def pathCriterion (θ : Param α) (e : ℕ → PairState) (x y : ℕ → α) (t : ℕ) : ℝ :=
  θ.criterion ((pathAlignment e x y t).filterMap Prod.fst)
    ((pathAlignment e x y t).filterMap Prod.snd)

variable {θ θ' : Param α}

/-- Closeness of coordinates is symmetric: if every coordinate of `θ'` is within `ρ` of the
corresponding coordinate of `θ`, then every coordinate of `θ` is within `ρ` of that of `θ'`. -/
theorem Close.symm {ρ : ℝ} (hc : θ.Close ρ θ') : θ'.Close ρ θ where
  trans s t := by rw [abs_sub_comm]; exact hc.trans s t
  f a := by rw [abs_sub_comm]; exact hc.f a
  g b := by rw [abs_sub_comm]; exact hc.g b
  h a b := by rw [abs_sub_comm]; exact hc.h a b
  hCtx a b c d := by rw [abs_sub_comm]; exact hc.hCtx a b c d
private theorem le_exp_mul_of_close {δ ρ a a' : ℝ} (hδ : 0 < δ) (ha : δ ≤ a)
    (h : |a' - a| ≤ ρ) : a' ≤ Real.exp (ρ / δ) * a := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans h
  have h1 : a' ≤ a + ρ := by linarith [le_abs_self (a' - a)]
  have h2 : ρ ≤ a * (ρ / δ) := by
    rw [mul_div_assoc', le_div_iff₀ hδ]; nlinarith
  have h3 : a * (1 + ρ / δ) ≤ a * Real.exp (ρ / δ) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (ρ / δ)]) (hδ.le.trans ha)
  nlinarith

private theorem leExp_of_close {δ ρ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (hθ' : θ'.Ge δ)
    (hc : θ.Close ρ θ') : LeExp (4 * (ρ / δ)) (ρ / δ) θ.toHMM θ'.toHMM where
  start s := PairState.stationaryDist_le (hθ.pos hδ).trans (hθ'.pos hδ).trans
    (fun s t => le_exp_mul_of_close hδ (hθ.trans s t) (hc.trans s t))
    (fun s t => le_exp_mul_of_close hδ (hθ'.trans s t) (hc.symm.trans s t)) s
  trans s t := le_exp_mul_of_close hδ (hθ.trans s t) (hc.trans s t)
  emitM a b := le_exp_mul_of_close hδ (hθ.h a b) (hc.h a b)
  emitCtx a b c d := le_exp_mul_of_close hδ (hθ.hCtx a b c d) (hc.hCtx a b c d)
  emitX a := le_exp_mul_of_close hδ (hθ.f a) (hc.f a)
  emitY b := le_exp_mul_of_close hδ (hθ.g b) (hc.g b)

private theorem pathCriterion_le_add {δ ρ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (hθ' : θ'.Ge δ)
    (hc : θ.Close ρ θ') (e : ℕ → PairState) (x y : ℕ → α) {t : ℕ} (ht : 1 ≤ t) :
    θ'.pathCriterion e x y t ≤ θ.pathCriterion e x y t + 8 * t * (ρ / δ) := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (hc.trans .M .M)
  have hη : 0 ≤ ρ / δ := div_nonneg hρ hδ.le
  set xs := (pathAlignment e x y t).filterMap Prod.fst
  set ys := (pathAlignment e x y t).filterMap Prod.snd
  have hlen : ((xs.length + ys.length : ℕ) : ℝ) ≤ 2 * t := by
    have h1 : xs.length ≤ t := (List.length_filterMap_le _ _).trans_eq
      (length_pathAlignment e x y t)
    have h2 : ys.length ≤ t := (List.length_filterMap_le _ _).trans_eq
      (length_pathAlignment e x y t)
    have : xs.length + ys.length ≤ 2 * t := by omega
    exact_mod_cast this
  have hQ := likelihood_pos (hθ.pos hδ) xs ys
  have hQ' := likelihood_pos (hθ'.pos hδ) xs ys
  have key := likelihood_le (leExp_of_close hδ hθ hθ' hc) (hθ.pos hδ).toHMM.nonneg
    (hθ'.pos hδ).toHMM.nonneg (by positivity) hη xs ys
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  simp only [pathCriterion, criterion]
  calc Real.log (θ'.toHMM.likelihood xs ys)
      ≤ Real.log (Real.exp (4 * (ρ / δ) + 2 * (xs.length + ys.length : ℕ) * (ρ / δ)) *
          θ.toHMM.likelihood xs ys) := Real.log_le_log hQ' key
    _ = 4 * (ρ / δ) + 2 * (xs.length + ys.length : ℕ) * (ρ / δ) +
          Real.log (θ.toHMM.likelihood xs ys) := by
        rw [Real.log_mul (Real.exp_pos _).ne' hQ.ne', Real.log_exp]
    _ ≤ Real.log (θ.toHMM.likelihood xs ys) + 8 * t * (ρ / δ) := by nlinarith

/-- **Uniform Lipschitz bound for the normalized criterion** (part iii of the consistency
result, with an explicit modulus). If `0 < δ`, all coordinates of `θ` and of `θ'` are at
least `δ`, and every coordinate of `θ'` is within `ρ` of the corresponding coordinate of `θ`,
then for every path `e`, all letter sequences `x`, `y` and every `t ≥ 1`,
`|θ.pathCriterion e x y t / t - θ'.pathCriterion e x y t / t| ≤ 8 * ρ / δ`. -/
theorem abs_pathCriterion_div_sub_le {δ ρ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ) (hθ' : θ'.Ge δ)
    (hc : θ.Close ρ θ') (e : ℕ → PairState) (x y : ℕ → α) {t : ℕ} (ht : 1 ≤ t) :
    |θ.pathCriterion e x y t / t - θ'.pathCriterion e x y t / t| ≤ 8 * ρ / δ := by
  have h1 := pathCriterion_le_add hδ hθ hθ' hc e x y ht
  have h2 := pathCriterion_le_add hδ hθ' hθ hc.symm e x y ht
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [← sub_div, abs_div, abs_of_pos ht', div_le_iff₀ ht', abs_le]
  have e : 8 * ρ / δ * (t : ℝ) = 8 * t * (ρ / δ) := by ring
  constructor <;> linarith

/-- **Uniform equicontinuity of the normalized criteria on `Θ_δ`** (Arribas-Gil and Matias
2011, Theorem, part iii). For every `δ > 0` and `ε > 0` there is `r > 0` such that for all
parameters `θ`, `θ'` whose coordinates are at least `δ` and differ by at most `r`, every path
`e`, all letter sequences `x`, `y` and every `t ≥ 1`,
`|θ.pathCriterion e x y t / t - θ'.pathCriterion e x y t / t| ≤ ε`. -/
theorem uniformEquicontinuous_pathCriterion {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ θ θ' : Param α, θ.Ge δ → θ'.Ge δ → θ.Close r θ' →
      ∀ (e : ℕ → PairState) (x y : ℕ → α) (t : ℕ), 1 ≤ t →
        |θ.pathCriterion e x y t / t - θ'.pathCriterion e x y t / t| ≤ ε := by
  refine ⟨ε * δ / 8, by positivity, fun θ θ' hθ hθ' hc e x y t ht => ?_⟩
  refine (abs_pathCriterion_div_sub_le hδ hθ hθ' hc e x y ht).trans_eq ?_
  field_simp


private theorem emit_le_one [Fintype α] {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ)
    (hs : θ.IsStochastic) (p : Option (Option α × Option α)) (c : Option α × Option α) :
    θ.toHMM.emit p c ≤ 1 := by
  have hp := hθ.pos hδ
  have hf : ∀ a, θ.f a ≤ 1 := fun a => hs.f_sum ▸
    Finset.single_le_sum (fun i _ => (hp.f i).le) (Finset.mem_univ a)
  have hg : ∀ b, θ.g b ≤ 1 := fun b => hs.g_sum ▸
    Finset.single_le_sum (fun i _ => (hp.g i).le) (Finset.mem_univ b)
  have hh : ∀ a b, θ.h a b ≤ 1 := fun a b => hs.h_sum ▸
    (Finset.single_le_sum (fun i _ => (hp.h a i).le) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, θ.h a b)
        (fun i _ => Finset.sum_nonneg fun j _ => (hp.h i j).le) (Finset.mem_univ a))
  have hk : ∀ a b c d, θ.hCtx a b c d ≤ 1 := fun a b c d => hs.hCtx_sum c d ▸
    (Finset.single_le_sum (fun i _ => (hp.hCtx a i c d).le) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, θ.hCtx a b c d)
        (fun i _ => Finset.sum_nonneg fun j _ => (hp.hCtx i j c d).le) (Finset.mem_univ a))
  rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
    simp [emit, matchEmit, toHMM, hf, hg, hh, hk]

private theorem le_emit {δ : ℝ} (hθ : θ.Ge δ) (p : Option (Option α × Option α))
    (c : Option α × Option α) (hc : c ≠ (none, none)) : δ ≤ θ.toHMM.emit p c := by
  rcases p with _ | ⟨_ | c', _ | d'⟩ <;> rcases c with ⟨_ | a, _ | b⟩ <;>
    simp_all [emit, matchEmit, toHMM, hθ.f, hθ.g, hθ.h, hθ.hCtx]

/-- **Superadditivity of the criterion up to a constant.** Over a finite alphabet, if `0 < δ`,
all coordinates of `θ` are at least `δ`, and the rows of `π` and the laws of `θ` have total mass
`1` (`θ.IsStochastic`), then
for all sequences `x₁`, `y₁`, `x₂`, `y₂`,
`2 * log δ + θ.criterion x₁ y₁ + θ.criterion x₂ y₂ ≤ θ.criterion (x₁ ++ x₂) (y₁ ++ y₂)`. -/
theorem criterion_append_ge [Fintype α] {δ : ℝ} (hδ : 0 < δ) (hθ : θ.Ge δ)
    (hs : θ.IsStochastic) (x₁ y₁ x₂ y₂ : List α) :
    2 * Real.log δ + θ.criterion x₁ y₁ + θ.criterion x₂ y₂ ≤
      θ.criterion (x₁ ++ x₂) (y₁ ++ y₂) := by
  have hp := hθ.pos hδ
  have hδ1 : δ ≤ 1 := by
    have := hs.trans_sum .M
    linarith [hθ.trans .M .M, hp.trans .M .X, hp.trans .M .Y]
  have hκ1 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ1
  have hκ : ∀ p c, δ ^ 2 * θ.toHMM.toAutomaton.weight none c ≤
      θ.toHMM.toAutomaton.weight (some p) c := by
    intro p c
    by_cases hc : c = (none, none)
    · subst hc; simp [toAutomaton, emit]
    · simp only [toAutomaton, stepWeight]
      have h1 : θ.toHMM.start (colState c) * θ.toHMM.emit none c ≤ 1 :=
        (mul_le_mul_of_nonneg_right (PairState.stationaryDist_le_one hp.trans _)
          (emit_nonneg hp.toHMM.nonneg _ _)).trans (by rw [one_mul]; exact emit_le_one hδ hθ hs _ _)
      have h2 : δ * δ ≤ θ.toHMM.trans (colState p) (colState c) * θ.toHMM.emit (some p) c :=
        mul_le_mul (hθ.trans _ _) (le_emit hθ _ _ hc) hδ.le (hp.trans _ _).le
      have h0 : 0 ≤ θ.toHMM.start (colState c) * θ.toHMM.emit none c :=
        mul_nonneg (PairState.stationaryDist_pos hp.trans _).le (emit_nonneg hp.toHMM.nonneg _ _)
      nlinarith
  have key := likelihood_append_ge hp.toHMM.nonneg hκ1 hκ x₁ y₁ x₂ y₂
  have hQ₁ := likelihood_pos hp x₁ y₁
  have hQ₂ := likelihood_pos hp x₂ y₂
  simp only [criterion]
  calc 2 * Real.log δ + Real.log (θ.toHMM.likelihood x₁ y₁) +
        Real.log (θ.toHMM.likelihood x₂ y₂)
      = Real.log (δ ^ 2 * (θ.toHMM.likelihood x₁ y₁ * θ.toHMM.likelihood x₂ y₂)) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hQ₁.ne' hQ₂.ne',
          Real.log_pow]
        push_cast; ring
    _ ≤ Real.log (θ.toHMM.likelihood (x₁ ++ x₂) (y₁ ++ y₂)) :=
        Real.log_le_log (by positivity) key

end Param

end Real

end ContextPairHMM

end Cslib.Bioinformatics.HMM
