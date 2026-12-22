/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.HMM.ContextPairHMM
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.NormNum

/-!
# Tests for context-dependent pair hidden Markov models

* `toy` is a context-dependent pair HMM over `Bool` with rational weights: the start weights
  differ from every row of the transition matrix, and the context kernel `h̃ (a, b | c, d)`
  depends on all four letters. The emission and path weights of single columns (`matchEmit`,
  `emit`, `stepWeight`, `toAutomaton`) are evaluated in every case, including the begin state
  and the invalid column `(none, none)`. The joint weights of three alignments and the
  criterion `likelihood` on six pairs of sequences are compared with values computed
  independently by brute force over all alignments. On the sequences `tt`, `ft` the criterion
  of `toy` differs from that of its classical pair HMM `toPairHMM`, which it equals once the
  kernel is replaced by `h` (`likelihood_eq_toPairHMM`).
* `toyR` is a real model with positive weights and `toyR'` the same model with halved start
  weights: `LeExp 0 0 toyR toyR'` holds and `LeExp 0 0 toyR' toyR` fails, and `alignProb_le`
  and `likelihood_le` apply. `half` (all weights `1/2`) satisfies the hypothesis of
  `likelihood_append_ge` with `κ = 1`.
* `π₁` is a transition matrix with tree weights `1/8`, `11/60`, `1/6` and stationary law
  `5/19`, `22/57`, `20/57`; the identity matrix has tree total `0`, its `stationaryDist` is `0`,
  and the point mass at `M` is a stationary probability vector of it, so
  `eq_stationaryDist` needs positive transitions.
* `θu` is a parameter over `Bool` with probability laws, marginals `f`, `g`, the
  identifiability conditions (i)–(iii), and coordinates at least `1/16`; `θind` fails
  (i)–(iii), two variants fail only (ii) or only (iii), `θrow` has a row of `π` summing to
  `5/4`, and `θzero` has a zero coordinate. `θπ` has transition matrix `π₁` (start law and mean
  step `(37/57, 35/57)` computed), `θa` has an asymmetric `h` and `f ≠ g`, and `θm` has
  marginals with `f ≠ g` and an asymmetric `h`.
* The path `M, X, Y, M` reads the alignment `(0, 10), (1, -), (-, 11), (2, 12)` from the letter
  sequences `i ↦ i` and `i ↦ 10 + i`, and the path `Y, X, X, M` reads
  `(-, 10), (0, -), (1, -), (2, 11)`. The theorems on parameters (positivity, the
  superadditivity bound, the uniform Lipschitz bound and uniform equicontinuity) are applied
  to `θu`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Bioinformatics.HMM.ContextPairHMMTest

open Cslib.Algorithms.Lean Cslib.Bioinformatics.HMM Cslib.Bioinformatics.HMM.ContextPairHMM

/-! ## A rational model -/

/-- Transition weights with distinct values. -/
def toyTrans : PairState → PairState → ℚ
  | .M, .M => 1 / 2 | .M, .X => 1 / 3 | .M, .Y => 1 / 6
  | .X, .M => 2 / 7 | .X, .X => 4 / 7 | .X, .Y => 1 / 7
  | .Y, .M => 3 / 11 | .Y, .X => 2 / 11 | .Y, .Y => 6 / 11

/-- Start weights with distinct values. -/
def toyStart : PairState → ℚ
  | .M => 3 / 5 | .X => 1 / 4 | .Y => 3 / 20

/-- A context-dependent pair HMM over `Bool` with rational weights. -/
def toy : ContextPairHMM Bool ℚ where
  start := toyStart
  trans := toyTrans
  emitM a b := match a, b with
    | false, false => 2 / 5 | false, true => 1 / 10 | true, false => 1 / 5 | true, true => 3 / 10
  emitCtx a b c d :=
    ((if a then 1 else 0) + 2 * (if b then 1 else 0) + 1) /
      (10 + 3 * (if c then 1 else 0) + 5 * (if d then 1 else 0))
  emitX a := if a then 2 / 5 else 3 / 5
  emitY b := if b then 3 / 4 else 1 / 4

/-! ### Single columns -/

example : toy.matchEmit (some (some true, some false)) false true = 3 / 13 := by decide +kernel
example : toy.matchEmit (some (some false, some true)) true true = 4 / 15 := by decide +kernel
example : toy.matchEmit none true false = 1 / 5 := by decide +kernel
example : toy.matchEmit (some (some true, none)) false true = 1 / 10 := by decide +kernel
example : toy.matchEmit (some (none, some true)) false false = 2 / 5 := by decide +kernel
example : toy.matchEmit (some (none, none)) true true = 3 / 10 := by decide +kernel

example : toy.emit none (some true, some false) = 1 / 5 := by decide +kernel
example : toy.emit (some (some true, some true)) (some false, some false) = 1 / 18 := by
  decide +kernel
example : toy.emit (some (some true, some true)) (some true, none) = 2 / 5 := by decide +kernel
example : toy.emit none (none, some false) = 1 / 4 := by decide +kernel
example : toy.emit (some (some false, none)) (none, none) = 0 := by decide +kernel

example : toy.stepWeight none .Y = 3 / 20 := by decide +kernel
example : toy.stepWeight (some (some true, none)) .Y = 1 / 7 := by decide +kernel
example : toy.stepWeight (some (none, some true)) .X = 2 / 11 := by decide +kernel
example : toy.stepWeight (some (some true, some false)) .M = 1 / 2 := by decide +kernel

example : toy.toAutomaton.weight (some (none, some true)) (some false, none) = 6 / 55 := by
  decide +kernel
example : toy.toAutomaton.next none (some true, none) = some (some true, none) := rfl
example : toy.toAutomaton.final (some (none, some true)) = 1 := rfl

/-! ### Joint weights and criteria (brute-force values) -/

/-- Two consecutive matches: the second uses the context kernel. -/
example : toy.alignProb [(some false, some true), (some true, some true)] = 1 / 125 := by
  decide +kernel

/-- A match after a gap column uses `h`. -/
example : toy.alignProb [(some true, none), (some false, some true)] = 1 / 350 := by
  decide +kernel

example : toy.alignProb [(some false, some true), (some true, none), (some true, some true)] =
    3 / 4375 := by decide +kernel

example : toy.alignProb [] = 1 := rfl

example : toy.likelihood [] [] = 1 := by decide +kernel
example : toy.likelihood [true] [false] = 389 / 3080 := by decide +kernel
example : toy.likelihood [true] [] = 1 / 10 := by decide +kernel
example : toy.likelihood [] [false, true] = 27 / 1760 := by decide +kernel
example : toy.likelihood [true, true] [false, true] = 13063 / 550550 := by decide +kernel
example : toy.likelihood [false, true, true] [true, false] = 1058731 / 311272500 := by
  decide +kernel

/-- The context changes the criterion: the classical pair HMM gives another value. -/
example : toy.toPairHMM.likelihood [true, true] [false, true] = 9853 / 423500 := by
  decide +kernel

/-- `toy` with the context kernel replaced by `h`. -/
def toyNoCtx : ContextPairHMM Bool ℚ := { toy with emitCtx := fun a b _ _ => toy.emitM a b }

example : toyNoCtx.likelihood [true, true] [false, true] = 9853 / 423500 := by decide +kernel

example : toy.toPairHMM.likelihood [] [] = 1 ∧ toy.toPairHMM.likelihood [true] [] = 1 / 10 := by
  decide +kernel

example (xs ys : List Bool) : toyNoCtx.likelihood xs ys = toyNoCtx.toPairHMM.likelihood xs ys :=
  toyNoCtx.likelihood_eq_toPairHMM (fun _ _ _ _ => rfl) xs ys

example : toy.likelihood [true] [false] =
    toy.alignProb [(some true, some false)] + toy.alignProb [(some true, none), (none, some false)]
      + toy.alignProb [(none, some false), (some true, none)] := by decide +kernel

example : toy.toAutomaton.alignWeight none
      ([(some true, none)] ++ [(some false, some false)]) =
    toy.toAutomaton.alignWeight none [(some true, none)] *
      toy.toAutomaton.alignWeight (some (some true, none)) [(some false, some false)] :=
  toy.alignWeight_append _ _ _

/-! ## Real models -/

/-- A real model with positive weights. -/
noncomputable def toyR : ContextPairHMM Bool ℝ where
  start s := toyStart s
  trans s t := toyTrans s t
  emitM a b := toy.emitM a b
  emitCtx a b c d := toy.emitCtx a b c d
  emitX a := toy.emitX a
  emitY b := toy.emitY b

/-- `toyR` with halved start weights. -/
noncomputable def toyR' : ContextPairHMM Bool ℝ := { toyR with start := fun s => toyR.start s / 2 }

theorem toyStart_pos (s : PairState) : (0 : ℝ) < toyStart s := by
  cases s <;> norm_num [toyStart]

theorem toyR_pos : toyR.Pos where
  start s := toyStart_pos s
  trans s t := by cases s <;> cases t <;> norm_num [toyR, toyTrans]
  emitM a b := by cases a <;> cases b <;> norm_num [toyR, toy]
  emitCtx a b c d := by cases a <;> cases b <;> cases c <;> cases d <;> norm_num [toyR, toy]
  emitX a := by cases a <;> norm_num [toyR, toy]
  emitY b := by cases b <;> norm_num [toyR, toy]

theorem toyR'_pos : toyR'.Pos :=
  { toyR_pos with start := fun s => by simp only [toyR']; exact half_pos (toyR_pos.start s) }

theorem leExp_toyR : LeExp 0 0 toyR toyR' where
  start s := by simp only [toyR', Real.exp_zero, one_mul]; linarith [toyR_pos.start s]
  trans s t := by simp [toyR']
  emitM a b := by simp [toyR']
  emitCtx a b c d := by simp [toyR']
  emitX a := by simp [toyR']
  emitY b := by simp [toyR']

example : ¬ LeExp 0 0 toyR' toyR := fun H => by
  have := H.start .M
  simp only [toyR', Real.exp_zero, one_mul] at this
  linarith [toyR_pos.start .M]

example (A : Alignment Bool) : toyR'.alignProb A ≤ Real.exp (0 + 2 * A.length * 0) *
    toyR.alignProb A :=
  alignProb_le leExp_toyR toyR_pos.nonneg toyR'_pos.nonneg le_rfl le_rfl A

example (xs ys : List Bool) : toyR'.likelihood xs ys ≤
    Real.exp (0 + 2 * (xs.length + ys.length : ℕ) * 0) * toyR.likelihood xs ys :=
  likelihood_le leExp_toyR toyR_pos.nonneg toyR'_pos.nonneg le_rfl le_rfl xs ys

example : 0 < toyR.toAutomaton.alignWeight none [(some true, none), (none, some false)] :=
  alignWeight_pos toyR_pos _ (by decide) none

example : ¬ (0 < toyR.toAutomaton.alignWeight none [(none, none)]) := by
  simp [AlignmentAutomaton.alignWeight, toAutomaton, emit]

/-- A model with a zero weight is not positive. -/
example : ¬ ({ toyR with emitX := fun _ => 0 } : ContextPairHMM Bool ℝ).Pos :=
  fun h => lt_irrefl _ (h.emitX true)

example : ¬ ({ toyR with emitY := fun _ => -1 } : ContextPairHMM Bool ℝ).Nonneg :=
  fun h => by have := h.emitY true; norm_num at this

/-- The real model all of whose weights are `1/2`. -/
noncomputable def half : ContextPairHMM Bool ℝ where
  start _ := 1 / 2
  trans _ _ := 1 / 2
  emitM _ _ := 1 / 2
  emitCtx _ _ _ _ := 1 / 2
  emitX _ := 1 / 2
  emitY _ := 1 / 2

theorem half_kappa (p c : Option Bool × Option Bool) :
    1 * half.toAutomaton.weight none c ≤ half.toAutomaton.weight (some p) c := by
  rcases p with ⟨_ | a, _ | b⟩ <;> rcases c with ⟨_ | c, _ | d⟩ <;>
    simp [toAutomaton, stepWeight, emit, matchEmit, half]

theorem half_nonneg : half.Nonneg where
  start _ := by norm_num [half]
  trans _ _ := by norm_num [half]
  emitM _ _ := by norm_num [half]
  emitCtx _ _ _ _ := by norm_num [half]
  emitX _ := by norm_num [half]
  emitY _ := by norm_num [half]

example (x₁ y₁ x₂ y₂ : List Bool) :
    1 * (half.likelihood x₁ y₁ * half.likelihood x₂ y₂) ≤
      half.likelihood (x₁ ++ x₂) (y₁ ++ y₂) :=
  likelihood_append_ge half_nonneg le_rfl half_kappa x₁ y₁ x₂ y₂

/-! ## The stationary law -/

/-- A transition matrix with distinct rows. -/
noncomputable def π₁ : PairState → PairState → ℝ
  | .M, .M => 1 / 2 | .M, .X => 1 / 3 | .M, .Y => 1 / 6
  | .X, .M => 1 / 4 | .X, .X => 1 / 2 | .X, .Y => 1 / 4
  | .Y, .M => 1 / 10 | .Y, .X => 3 / 10 | .Y, .Y => 3 / 5

theorem π₁_pos (s t : PairState) : 0 < π₁ s t := by cases s <;> cases t <;> norm_num [π₁]

theorem π₁_row (s : PairState) : π₁ s .M + π₁ s .X + π₁ s .Y = 1 := by
  cases s <;> norm_num [π₁]

example : PairState.treeWeight π₁ .M = 1 / 8 := by norm_num [PairState.treeWeight, π₁]
example : PairState.treeWeight π₁ .X = 11 / 60 := by norm_num [PairState.treeWeight, π₁]
example : PairState.treeWeight π₁ .Y = 1 / 6 := by norm_num [PairState.treeWeight, π₁]
example : PairState.treeTotal π₁ = 19 / 40 := by
  norm_num [PairState.treeTotal, PairState.treeWeight, π₁]

theorem stationaryDist_π₁_M : PairState.stationaryDist π₁ .M = 5 / 19 := by
  norm_num [PairState.stationaryDist, PairState.treeTotal, PairState.treeWeight, π₁]

theorem stationaryDist_π₁_X : PairState.stationaryDist π₁ .X = 22 / 57 := by
  norm_num [PairState.stationaryDist, PairState.treeTotal, PairState.treeWeight, π₁]

theorem stationaryDist_π₁_Y : PairState.stationaryDist π₁ .Y = 20 / 57 := by
  norm_num [PairState.stationaryDist, PairState.treeTotal, PairState.treeWeight, π₁]

example (t : PairState) : PairState.stationaryDist π₁ .M * π₁ .M t +
    PairState.stationaryDist π₁ .X * π₁ .X t + PairState.stationaryDist π₁ .Y * π₁ .Y t =
      PairState.stationaryDist π₁ t :=
  PairState.stationaryDist_mul π₁_row t

example : PairState.stationaryDist π₁ .M + PairState.stationaryDist π₁ .X +
    PairState.stationaryDist π₁ .Y = 1 := by
  rw [stationaryDist_π₁_M, stationaryDist_π₁_X, stationaryDist_π₁_Y]; norm_num

/-- The law `5/19, 22/57, 20/57`. -/
noncomputable def ν₁ : PairState → ℝ
  | .M => 5 / 19 | .X => 22 / 57 | .Y => 20 / 57

/-- `ν₁` is the stationary law of `π₁`, by uniqueness. -/
example (s : PairState) : ν₁ s = PairState.stationaryDist π₁ s :=
  PairState.eq_stationaryDist π₁_pos π₁_row (fun t => by cases t <;> norm_num [π₁, ν₁])
    (by norm_num [ν₁]) s

example : PairState.stationaryDist π₁ .X ≤ Real.exp (4 * 0) * PairState.stationaryDist π₁ .X :=
  PairState.stationaryDist_le π₁_pos π₁_pos (fun _ _ => by simp) (fun _ _ => by simp) .X

/-- The identity matrix. -/
noncomputable def πid (s t : PairState) : ℝ := if s = t then 1 else 0

example : PairState.treeTotal πid = 0 := by
  norm_num [PairState.treeTotal, PairState.treeWeight, πid]

example (s : PairState) : PairState.stationaryDist πid s = 0 := by
  cases s <;> norm_num [PairState.stationaryDist, PairState.treeTotal, PairState.treeWeight, πid]

/-- The point mass at `M` is stationary for the identity matrix but differs from
`stationaryDist πid`: positivity is needed in `eq_stationaryDist`. -/
example : (∀ t, (if t = PairState.M then (1 : ℝ) else 0) * πid .M t + 0 * πid .X t +
    0 * πid .Y t = if t = .M then 1 else 0) ∧
    (1 : ℝ) ≠ PairState.stationaryDist πid .M := by
  refine ⟨fun t => by cases t <;> norm_num [πid], ?_⟩
  norm_num [PairState.stationaryDist, PairState.treeTotal, PairState.treeWeight, πid]

/-! ## Parameters -/

/-- A parameter with uniform transitions, uniform `f` and `g`, `h a b = 3/8` on the diagonal
and `1/8` off it, and `h̃ (a, b | c, d) = 7/16` on the diagonal and `1/16` off it. -/
noncomputable def θu : Param Bool where
  trans _ _ := 1 / 3
  f _ := 1 / 2
  g _ := 1 / 2
  h a b := if a = b then 3 / 8 else 1 / 8
  hCtx a b _ _ := if a = b then 7 / 16 else 1 / 16

theorem θu_ge : θu.Ge (1 / 16) where
  trans _ _ := by norm_num [θu]
  f _ := by norm_num [θu]
  g _ := by norm_num [θu]
  h a b := by by_cases hab : a = b <;> norm_num [θu, hab]
  hCtx a b _ _ := by by_cases hab : a = b <;> norm_num [θu, hab]

theorem θu_stochastic : θu.IsStochastic where
  trans_sum _ := by norm_num [θu]
  f_sum := by norm_num [θu]
  g_sum := by norm_num [θu]
  h_sum := by norm_num [θu]
  hCtx_sum _ _ := by norm_num [θu]

theorem θu_identifiable : θu.Identifiable where
  h_ne := ⟨true, true, by norm_num [θu]⟩
  hCtx_ne_prod := ⟨true, true, true, true, by norm_num [θu]⟩
  hCtx_ne_h := ⟨true, true, true, true, by norm_num [θu]⟩

theorem θu_marginals : θu.HasMarginals where
  h_fst a := by cases a <;> norm_num [θu]
  h_snd b := by cases b <;> norm_num [θu]
  hCtx_fst _ _ a := by cases a <;> norm_num [θu]
  hCtx_snd _ _ b := by cases b <;> norm_num [θu]

example : θu.Pos := θu_ge.pos (by norm_num)
example : θu.toHMM.Pos := (θu_ge.pos (by norm_num)).toHMM
example : θu.toHMM.emitCtx true true false false = 7 / 16 := by norm_num [Param.toHMM, θu]
example : θu.toHMM.emitM true false = 1 / 8 := by norm_num [Param.toHMM, θu]
example : θu.toHMM.emitX true = θu.f true ∧ θu.toHMM.emitY false = θu.g false := ⟨rfl, rfl⟩
example : θu.toHMM.trans .X .Y = 1 / 3 := rfl
example : θu.toHMM.start .Y = 1 / 3 := by
  norm_num [Param.toHMM, PairState.stationaryDist, PairState.treeTotal, PairState.treeWeight, θu]
example (xs ys : List Bool) : θu.criterion xs ys = Real.log (θu.toHMM.likelihood xs ys) := rfl
example : θu.meanStep = (2 / 3, 2 / 3) := by
  norm_num [Param.meanStep, PairState.stationaryDist, PairState.treeTotal,
    PairState.treeWeight, θu]

/-- A parameter with transition matrix `π₁`. -/
noncomputable def θπ : Param Bool := { θu with trans := π₁ }

example : θπ.meanStep = (37 / 57, 35 / 57) := by
  simp only [Param.meanStep, θπ, stationaryDist_π₁_M, stationaryDist_π₁_X, stationaryDist_π₁_Y]
  norm_num

/-- Independent emissions: conditions (i)–(iii) fail. -/
noncomputable def θind : Param Bool :=
  { θu with h := fun _ _ => 1 / 4, hCtx := fun _ _ _ _ => 1 / 4 }

example : ¬ θind.Identifiable := fun H => by
  obtain ⟨a, b, hab⟩ := H.h_ne
  exact hab (by norm_num [θind, θu])

/-- Only condition (iii) fails. -/
example : ¬ ({ θu with hCtx := fun a b _ _ => θu.h a b } : Param Bool).Identifiable := fun H => by
  obtain ⟨a, b, c, d, h⟩ := H.hCtx_ne_h
  exact h rfl

/-- Only condition (ii) fails. -/
example : ¬ ({ θu with hCtx := fun _ _ _ _ => 1 / 4 } : Param Bool).Identifiable := fun H => by
  obtain ⟨a, b, c, d, h⟩ := H.hCtx_ne_prod
  exact h (by norm_num [θu])

/-- A row of `π` sums to `5/4`. -/
noncomputable def θrow : Param Bool :=
  { θu with trans := fun s t => if s = .M ∧ t = .M then 7 / 12 else 1 / 3 }

example : ¬ θrow.IsStochastic := fun H => by
  have := H.trans_sum .M
  norm_num [θrow] at this

example : ¬ ({ θu with f := fun a => if a then 1 else 1 / 2 } : Param Bool).IsStochastic :=
  fun H => by have := H.f_sum; norm_num at this

example : ¬ ({ θu with
    hCtx := fun a b c _ => (if c then (if b then 1 / 2 else 1 / 4) else θu.hCtx a b c c) } :
    Param Bool).HasMarginals := fun H => by
  have := H.hCtx_fst true true true
  norm_num [θu] at this

example : ¬ ({ θu with h := fun a b => if a ∧ b then 1 / 2 else 1 / 6 } :
    Param Bool).HasMarginals :=
  fun H => by have := H.h_fst true; norm_num [θu] at this

/-- A zero coordinate. -/
noncomputable def θzero : Param Bool := { θu with g := fun b => if b then 0 else 1 }

example : ¬ θzero.Pos := fun H => by have := H.g true; simp [θzero] at this
example : ¬ θzero.Ge (1 / 100) := fun H => by have := H.g true; norm_num [θzero] at this

example : θu.Close (1 / 8) θu := by
  constructor <;> intros <;> simp

example : ¬ θu.Close (1 / 8) θzero := fun H => by
  have := H.g true; norm_num [θzero, θu, abs_of_nonneg] at this

example : θzero.Close (1 / 2) θu := by
  refine ⟨fun _ _ => by simp [θzero], fun _ => by simp [θzero], fun b => ?_,
    fun _ _ => by simp [θzero], fun _ _ _ _ => by simp [θzero]⟩
  cases b <;> norm_num [θzero, θu]

example (xs ys : List Bool) : 0 < θu.toHMM.likelihood xs ys :=
  Param.likelihood_pos (θu_ge.pos (by norm_num)) xs ys

example (x₁ y₁ x₂ y₂ : List Bool) :
    2 * Real.log (1 / 16) + θu.criterion x₁ y₁ + θu.criterion x₂ y₂ ≤
      θu.criterion (x₁ ++ x₂) (y₁ ++ y₂) :=
  Param.criterion_append_ge (by norm_num) θu_ge θu_stochastic x₁ y₁ x₂ y₂

/-! ## Paths -/

/-- The path `M, X, Y, M, M, …`. -/
def ePath (k : ℕ) : PairState := [PairState.M, .X, .Y].getD k .M

example : countX ePath 4 = 3 ∧ countY ePath 4 = 3 ∧ countX ePath 3 = 2 ∧ countY ePath 2 = 1 := by
  decide

example : pathColumn ePath (fun i => i) (fun i => 10 + i) 2 = (none, some 11) := by decide
example : pathColumn ePath (fun i => i) (fun i => 10 + i) 1 = (some 1, none) := by decide

example : pathAlignment ePath (fun i => i) (fun i => 10 + i) 4 =
    [(some 0, some 10), (some 1, none), (none, some 11), (some 2, some 12)] := by decide

example : pathAlignment ePath (fun i => i) (fun i => 10 + i) 0 = [] := rfl

example : (pathAlignment ePath (fun i => i) (fun i => 10 + i) 4).filterMap Prod.fst =
    (List.range (countX ePath 4)).map (fun i => i) :=
  filterMap_fst_pathAlignment _ _ _ _

example : (pathAlignment ePath (fun i => i) (fun i => 10 + i) 4).filterMap Prod.snd =
    [10, 11, 12] := by
  rw [filterMap_snd_pathAlignment]; decide

example (x y : ℕ → Bool) (t : ℕ) : (pathAlignment ePath x y t).length = t :=
  length_pathAlignment _ _ _ _

example (x y : ℕ → Bool) (k : ℕ) : pathColumn ePath x y k ≠ (none, none) :=
  pathColumn_ne _ _ _ _

example (x y : ℕ → Bool) (t : ℕ) : θu.pathCriterion ePath x y t =
    θu.criterion ((pathAlignment ePath x y t).filterMap Prod.fst)
      ((pathAlignment ePath x y t).filterMap Prod.snd) := rfl

example (x y : ℕ → Bool) (t : ℕ) (ht : 1 ≤ t) :
    |θu.pathCriterion ePath x y t / t - θu.pathCriterion ePath x y t / t| ≤ 8 * 0 / (1 / 16) :=
  Param.abs_pathCriterion_div_sub_le (by norm_num) θu_ge θu_ge
    ⟨fun _ _ => by simp, fun _ => by simp, fun _ => by simp, fun _ _ => by simp,
      fun _ _ _ _ => by simp⟩ ePath x y ht

example : ∃ r > 0, ∀ θ θ' : Param Bool, θ.Ge (1 / 16) → θ'.Ge (1 / 16) → θ.Close r θ' →
    ∀ (e : ℕ → PairState) (x y : ℕ → Bool) (t : ℕ), 1 ≤ t →
      |θ.pathCriterion e x y t / t - θ'.pathCriterion e x y t / t| ≤ 1 / 100 :=
  Param.uniformEquicontinuous_pathCriterion (by norm_num) (by norm_num)

example (h : θzero.Close (1 / 2) θu) : θu.Close (1 / 2) θzero := h.symm

/-! ## Additional fixtures -/

example : θπ.toHMM.start .M = 5 / 19 := stationaryDist_π₁_M
example : θπ.toHMM.trans .M .X = 1 / 3 := by norm_num [Param.toHMM, θπ, π₁]
example : θu.toHMM.emitCtx true false false false = 1 / 16 := by norm_num [Param.toHMM, θu]

/-- A parameter with an asymmetric `h` and `f ≠ g`. -/
noncomputable def θa : Param Bool where
  trans _ _ := 1 / 3
  f a := if a then 1 / 2 else 1 / 3
  g b := if b then 1 / 3 else 1 / 5
  h a b := if a then (if b then 1 / 2 else 1 / 4) else 1 / 8
  hCtx _ _ _ _ := 1 / 4

example : θa.toHMM.emitM true false = 1 / 4 := by norm_num [Param.toHMM, θa]
example : θa.toHMM.emitX true = 1 / 2 := by norm_num [Param.toHMM, θa]
example : θa.toHMM.emitY true = 1 / 3 := by norm_num [Param.toHMM, θa]

/-- A parameter with marginals `f = (3/5, 2/5)` and `g = (1/2, 1/2)` and an asymmetric `h`. -/
noncomputable def θm : Param Bool where
  trans _ _ := 1 / 3
  f a := if a then 2 / 5 else 3 / 5
  g _ := 1 / 2
  h a b := match a, b with
    | false, false => 7 / 20 | false, true => 1 / 4 | true, false => 3 / 20 | true, true => 1 / 4
  hCtx a b _ _ := match a, b with
    | false, false => 7 / 20 | false, true => 1 / 4 | true, false => 3 / 20 | true, true => 1 / 4

example : θm.HasMarginals where
  h_fst a := by cases a <;> norm_num [θm]
  h_snd b := by cases b <;> norm_num [θm]
  hCtx_fst _ _ a := by cases a <;> norm_num [θm]
  hCtx_snd _ _ b := by cases b <;> norm_num [θm]

example : θm.IsStochastic where
  trans_sum _ := by norm_num [θm]
  f_sum := by norm_num [θm]
  g_sum := by norm_num [θm]
  h_sum := by norm_num [θm]
  hCtx_sum _ _ := by norm_num [θm]

/-- The path `Y, X, X, M, M, …`. -/
def ePath2 (k : ℕ) : PairState := [PairState.Y, .X, .X].getD k .M

example : pathAlignment ePath2 (fun i => i) (fun i => 10 + i) 4 =
    [(none, some 10), (some 0, none), (some 1, none), (some 2, some 11)] := by decide

example : countX ePath2 3 = 2 ∧ countY ePath2 3 = 1 := by decide

end Cslib.Bioinformatics.HMM.ContextPairHMMTest
