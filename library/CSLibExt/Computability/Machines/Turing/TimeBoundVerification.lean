/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.Code
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import CSLibExt.Computability.Machines.Turing.SingleTape.Classes
public import Mathlib.Basic.NNReal.Defs

/-!
# Running-time verification predicates for Turing machines

Following Gajser, a bound assigns a budget to each input length, and every input must halt
within its budget. There is no monotonicity or computability assumption on the bound. For a
class of bounds, a single member of the class must bound the machine on all inputs.

## Model conventions

These are predicates for the CSLib models, not identifications with Gajser's machines. Both
models start in a nonhalting state and count the transition into their single halting state
rather than distinguishing accepting and rejecting states. In `SingleTapeTM`, an injective
letter map from a nonempty input alphabet models Gajser's inclusion into the nonblank tape
alphabet; `id` allows the whole alphabet. The predicates also allow arbitrary letter maps.
CSLib allows the single-tape head to stay put and imposes no condition on the final tape.
Unlike Gajser's multi-tape machine, CSLib's has a clamped read-only input head and a write-only
output tape, in addition to its two-way infinite work tapes. We ignore the output when checking
halting. Each `MultiTapeTM.Code k` is a binary table with `k` work tapes, whose run visits only
finitely many states and whose numeric encoding is injective on tables; distinct tables can
denote the same machine. No encoding of CSLib single-tape machines or correspondence to Gajser's
machine encodings is asserted here.

## References

- D. Gajser, *Verifying time complexity of Turing machines*, Theoretical Computer Science
  600:86–97 (2015), [arXiv:1307.3648v2](https://arxiv.org/abs/1307.3648v2), §§1–2.
-/

@[expose] public section

open scoped NNReal
open Relation

namespace Cslib.Turing.SingleTapeTM

variable {Input : Type*} {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]

/-- **Bounded single-tape halting.** The deterministic machine `tm` halts within `steps` on `w`
if its initial configuration on `w` reaches a configuration with no next state in at most
`steps` transitions. The transition into the halting state counts, and the final tape is
unrestricted. -/
def HaltsWithinTime (tm : SingleTapeTM Symbol) (w : List Symbol) (steps : ℕ) : Prop :=
  ∃ c : tm.Cfg, RelatesWithinSteps tm.TransitionRelation (tm.initCfg w) c steps ∧ c.state = none

/-- A machine that halts on an input within one budget also halts within any larger budget. -/
theorem HaltsWithinTime.mono {tm : SingleTapeTM Symbol} {w : List Symbol} {s t : ℕ}
    (h : tm.HaltsWithinTime w s) (hst : s ≤ t) : tm.HaltsWithinTime w t := by
  obtain ⟨c, hrun, hc⟩ := h
  exact ⟨c, RelatesWithinSteps.mono hst hrun, hc⟩

/-- Bounded halting implies halting on the same input without a specified budget. -/
theorem HaltsWithinTime.haltsOn {tm : SingleTapeTM Symbol} {w : List Symbol} {t : ℕ}
    (h : tm.HaltsWithinTime w t) : tm.HaltsOn w := by
  obtain ⟨c, ⟨_, _, hrun⟩, hc⟩ := h
  exact ⟨c, hrun.reflTransGen, hc⟩

/-- Producing a CSLib output word within a budget implies halting within that budget. -/
theorem OutputsWithinTime.haltsWithinTime {tm : SingleTapeTM Symbol} {w out : List Symbol}
    {t : ℕ} (h : tm.OutputsWithinTime w out t) : tm.HaltsWithinTime w t :=
  ⟨tm.haltCfg out, h, rfl⟩

/-- A single-tape machine starts in a nonhalting state, so zero steps cannot suffice. -/
theorem not_haltsWithinTime_zero (tm : SingleTapeTM Symbol) (w : List Symbol) :
    ¬tm.HaltsWithinTime w 0 := by
  rintro ⟨c, h, hc⟩
  rw [← h.zero] at hc
  cases hc

/-- **Uniform single-tape time bound.** For every word `w` over `Input`, `tm` must halt on
`w.map ι` in at most `t w.length` transitions. The budget uses the original word length;
the letter map preserves that length. An injective `ι` represents inclusion of the input
alphabet into the nonblank tape alphabet. Taking `ι = id` ranges over the whole alphabet. -/
def TimeBoundedBy (tm : SingleTapeTM Symbol) (ι : Input → Symbol) (t : ℕ → ℕ) : Prop :=
  ∀ w : List Input, tm.HaltsWithinTime (w.map ι) (t w.length)

/-- Increasing the budget pointwise preserves a uniform natural-valued bound for the same
input letter map. -/
theorem TimeBoundedBy.mono {tm : SingleTapeTM Symbol} {ι : Input → Symbol} {s t : ℕ → ℕ}
    (h : tm.TimeBoundedBy ι s) (hst : ∀ n, s n ≤ t n) : tm.TimeBoundedBy ι t :=
  fun w ↦ (h w).mono (hst w.length)

/-- **Real single-tape time bound.** For every word `w` over `Input`, `tm` must halt on
`w.map ι` within the natural floor of `t w.length` transitions. There is no monotonicity
or computability requirement on the nonnegative real budget `t`. -/
def TimeBoundedByReal (tm : SingleTapeTM Symbol) (ι : Input → Symbol) (t : ℕ → ℝ≥0) : Prop :=
  tm.TimeBoundedBy ι fun n ↦ ⌊(t n : ℝ)⌋₊

/-- Increasing the nonnegative real budget pointwise preserves a uniform bound for the same
input letter map. -/
theorem TimeBoundedByReal.mono {tm : SingleTapeTM Symbol} {ι : Input → Symbol} {s t : ℕ → ℝ≥0}
    (h : tm.TimeBoundedByReal ι s) (hst : ∀ n, s n ≤ t n) : tm.TimeBoundedByReal ι t :=
  TimeBoundedBy.mono h fun n ↦ Nat.floor_le_floor (NNReal.coe_mono (hst n))

/-- Flooring a nonnegative real budget does not change the comparison with the number of
transitions: for every input word `w`, the encoded word `w.map ι` must reach a halting
configuration in some integral number of steps at most `t w.length`. -/
theorem timeBoundedByReal_iff (tm : SingleTapeTM Symbol) (ι : Input → Symbol) (t : ℕ → ℝ≥0) :
    tm.TimeBoundedByReal ι t ↔ ∀ w : List Input, ∃ (c : tm.Cfg) (s : ℕ),
      (s : ℝ) ≤ t w.length ∧ RelatesInSteps tm.TransitionRelation (tm.initCfg (w.map ι)) c s ∧
        c.state = none := by
  constructor
  · intro h w
    obtain ⟨c, ⟨s, hs, hrun⟩, hc⟩ := h w
    exact ⟨c, s, (Nat.le_floor_iff (NNReal.coe_nonneg _)).mp hs, hrun, hc⟩
  · intro h w
    obtain ⟨c, s, hs, hrun, hc⟩ := h w
    exact ⟨c, ⟨s, (Nat.le_floor_iff (NNReal.coe_nonneg _)).mpr hs, hrun⟩, hc⟩

/-- **Single-tape verification for a class of bounds.** The machine is a yes-instance if there
is one `t ∈ F` such that for every word `w` over `Input`, it halts on `w.map ι` within the
budget at `w.length`. This is a predicate on machines, not their encodings. -/
def TimeBoundedByClass (tm : SingleTapeTM Symbol) (ι : Input → Symbol)
    (F : Set (ℕ → ℝ≥0)) : Prop :=
  ∃ t ∈ F, tm.TimeBoundedByReal ι t

end Cslib.Turing.SingleTapeTM

namespace Cslib.Turing.MultiTapeTM

variable {k : ℕ} {Symbol State : Type*}

/-- **Real multi-tape time bound.** A deterministic CSLib multi-tape machine satisfies a fixed
nonnegative real time bound `t` if on every word `w` it halts within the natural floor of
`t w.length` transitions. No assumption is made on the halting output or the regularity of `t`.
-/
def TimeBoundedByReal (tm : Turing.MultiTapeTM k Symbol State) (t : ℕ → ℝ≥0) : Prop :=
  TimeBoundedBy tm fun n ↦ ⌊(t n : ℝ)⌋₊

/-- Flooring does not change a real multi-tape time bound: on every input the first halting step
is at most the floored budget exactly when it is at most the original budget. -/
theorem timeBoundedByReal_iff (tm : Turing.MultiTapeTM k Symbol State) (t : ℕ → ℝ≥0) :
    TimeBoundedByReal tm t ↔ ∀ w, ∃ s : ℕ, (s : ℝ) ≤ t w.length ∧
      tm.HaltsAt (tm.initCfg w) s := by
  constructor
  · intro h w
    obtain ⟨s, hs, hhalt⟩ := _root_.Turing.MultiTapeTM.exists_haltsAt
      (runsInTime_iff_halted.mp (h w))
    exact ⟨s, (Nat.le_floor_iff (NNReal.coe_nonneg _)).mp hs, hhalt⟩
  · intro h w
    obtain ⟨s, hs, hhalt⟩ := h w
    exact runsInTime_iff_halted.mpr <|
      halted_runFrom_mono ((Nat.le_floor_iff (NNReal.coe_nonneg _)).mpr hs) hhalt.halted

namespace Code

/-- **Fixed-bound multi-tape verification.** A finite binary table with `k` work tapes is a
yes-instance for `t` if its decoded machine halts on every binary word `w` within the budget
`t w.length`, regardless of its output. -/
def TimeBoundedByReal (c : Code k) (t : ℕ → ℝ≥0) : Prop := MultiTapeTM.TimeBoundedByReal c.toTM t

/-- **Multi-tape verification for a class of bounds.** A finite binary table with `k` work tapes
is a yes-instance for `F` if one `t ∈ F` bounds the decoded machine's running time on every
binary word `w` by `t w.length`. -/
def TimeBoundedByClass (c : Code k) (F : Set (ℕ → ℝ≥0)) : Prop :=
  ∃ t ∈ F, c.TimeBoundedByReal t

/-- A binary multi-tape code satisfies a fixed time bound exactly when the clocked evaluator
returns some result on each input with the floored clock for that input's length. This is still
an all-inputs predicate: the evaluator checks only one input at a time. -/
theorem timeBoundedByReal_iff_evalSteps (c : Code k) (t : ℕ → ℝ≥0) :
    c.TimeBoundedByReal t ↔ ∀ w, (c.evalSteps w ⌊(t w.length : ℝ)⌋₊).isSome :=
  forall_congr' fun w ↦ (c.isSome_evalSteps_iff_runsInTime w _).symm

end Code
end Cslib.Turing.MultiTapeTM
