/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.LTL.FairInitialPaths
public import CSLibExt.Foundations.Semantics.LTS.InductiveInvariant
public import Cslib.Computability.Languages.SafetyLiveness

/-!
# Realizable fairness preserves linear-time safety

For a labelled transition system with initial states and a state labelling, and a fairness
assumption `A` (a finite conjunction of unconditional, strong and weak LTL fairness constraints,
as packaged by `WantedExt.Logic.FairInitialPathsWanted.FairPathSemantics`), `A` is realizable when
every state reachable from an initial state (`Cslib.LTS.reachableFrom`) begins a fair path. The
trace of a path is its label word. For a safety property `P` of label words (every word outside
`P` has a bad prefix, `Cslib.ωLanguage.isSafety_iff`), realizability makes the traces of all
initial paths lie in `P` exactly when the traces of all fair initial paths do.

The proof splices a finite bad prefix of an initial path, of `n ≥ 0` states, onto a fair path
from the state at index `n`, keeping one copy of that state at the junction; for `n = 0` the
splice is the fair path itself. Fairness of the splice comes from tail invariance: each fairness
constraint, and so each finite conjunction of them, holds on a sequence exactly when it holds on
each of its suffixes, since `G F C` says that `C` holds at infinitely many positions and `F G B`
that `B` holds at every position from some point on.
-/

@[expose] public section

namespace Cslib.LTL.Fairness

open WantedExt.Logic.FairInitialPathsWanted Semantics

variable {State Label Atom : Type*}

/-! ### Tail invariance -/

/-- An LTL formula is tail invariant under a valuation when, for every state sequence and every
`n`, it holds on the suffix from index `n` exactly when it holds on the whole sequence. -/
def TailInvariant (valuation : State → Atom → Prop) (φ : Formula Atom) : Prop :=
  ∀ (run : ℕ → State) (n : ℕ), Satisfies valuation (shiftSeq run n) φ ↔ Satisfies valuation run φ

/-- `G F φ` holds on a sequence exactly when, beyond every index `k`, some suffix from an index
`j ≥ k` satisfies `φ`. -/
theorem satisfies_always_eventually_iff {valuation : State → Atom → Prop} {run : ℕ → State}
    {φ : Formula Atom} :
    Satisfies valuation run (Formula.always (Formula.eventually φ)) ↔
      ∀ k, ∃ j, k ≤ j ∧ Satisfies valuation (shiftSeq run j) φ := by
  simp only [Satisfies.always_iff, SatisfiesAt, Satisfies.eventually_iff, shiftSeq_add]
  constructor
  · intro h k
    obtain ⟨j, hj⟩ := h k
    exact ⟨k + j, Nat.le_add_right k j, hj⟩
  · intro h k
    obtain ⟨j, hkj, hj⟩ := h k
    refine ⟨j - k, ?_⟩
    rwa [Nat.add_sub_cancel' hkj]

/-- `F G φ` holds on a sequence exactly when, from some index `k` on, every suffix from an index
`j ≥ k` satisfies `φ`. -/
theorem satisfies_eventually_always_iff {valuation : State → Atom → Prop} {run : ℕ → State}
    {φ : Formula Atom} :
    Satisfies valuation run (Formula.eventually (Formula.always φ)) ↔
      ∃ k, ∀ j, k ≤ j → Satisfies valuation (shiftSeq run j) φ := by
  simp only [Satisfies.eventually_iff, SatisfiesAt, Satisfies.always_iff, shiftSeq_add]
  constructor
  · rintro ⟨k, h⟩
    refine ⟨k, fun j hkj => ?_⟩
    have hj := h (j - k)
    rwa [Nat.add_sub_cancel' hkj] at hj
  · rintro ⟨k, h⟩
    exact ⟨k, fun j => h (k + j) (Nat.le_add_right k j)⟩

/-- `G F φ` is tail invariant for every LTL formula `φ`. -/
theorem tailInvariant_always_eventually (valuation : State → Atom → Prop) (φ : Formula Atom) :
    TailInvariant valuation (Formula.always (Formula.eventually φ)) := by
  intro run n
  simp only [satisfies_always_eventually_iff, shiftSeq_add]
  constructor
  · intro h k
    obtain ⟨j, hkj, hj⟩ := h k
    exact ⟨n + j, by omega, hj⟩
  · intro h k
    obtain ⟨j, hkj, hj⟩ := h (n + k)
    refine ⟨j - n, by omega, ?_⟩
    rwa [Nat.add_sub_cancel' (by omega : n ≤ j)]

/-- `F G φ` is tail invariant for every LTL formula `φ`. -/
theorem tailInvariant_eventually_always (valuation : State → Atom → Prop) (φ : Formula Atom) :
    TailInvariant valuation (Formula.eventually (Formula.always φ)) := by
  intro run n
  simp only [satisfies_eventually_always_iff, shiftSeq_add]
  constructor
  · rintro ⟨k, h⟩
    refine ⟨n + k, fun j hj => ?_⟩
    have hj' := h (j - n) (by omega)
    rwa [Nat.add_sub_cancel' (by omega : n ≤ j)] at hj'
  · rintro ⟨k, h⟩
    exact ⟨k, fun j hj => h (n + j) (by omega)⟩

/-- Truth is tail invariant. -/
theorem tailInvariant_top (valuation : State → Atom → Prop) :
    TailInvariant valuation (Formula.top : Formula Atom) :=
  fun _ _ => Iff.rfl

/-- A conjunction of tail-invariant formulas is tail invariant. -/
theorem TailInvariant.and {valuation : State → Atom → Prop} {φ ψ : Formula Atom}
    (hφ : TailInvariant valuation φ) (hψ : TailInvariant valuation ψ) :
    TailInvariant valuation (Formula.and φ ψ) :=
  fun run n => and_congr (hφ run n) (hψ run n)

/-- An implication between tail-invariant formulas is tail invariant. -/
theorem TailInvariant.imp {valuation : State → Atom → Prop} {φ ψ : Formula Atom}
    (hφ : TailInvariant valuation φ) (hψ : TailInvariant valuation ψ) :
    TailInvariant valuation (Formula.imp φ ψ) := by
  intro run n
  rw [Satisfies.imp_iff, Satisfies.imp_iff, hφ run n, hψ run n]

variable {lts : LTS State Label} {initial : Set State} {labelling : State → Set Atom}

/-- Every unconditional, strong or weak fairness constraint is tail invariant. -/
theorem tailInvariant_constraintFormula (S : FairPathSemantics lts initial labelling)
    (valuation : State → Atom → Prop) (c : FairnessConstraint Atom) :
    TailInvariant valuation (S.constraintFormula c) := by
  cases c with
  | unconditional C =>
      rw [S.unconditional_spec]
      exact tailInvariant_always_eventually valuation _
  | strong B C =>
      rw [S.strong_spec]
      exact (tailInvariant_always_eventually valuation _).imp
        (tailInvariant_always_eventually valuation _)
  | weak B C =>
      rw [S.weak_spec]
      exact (tailInvariant_eventually_always valuation _).imp
        (tailInvariant_always_eventually valuation _)

/-- Every finite fairness assumption, including the empty one, is tail invariant. -/
theorem tailInvariant_assumptionFormula (S : FairPathSemantics lts initial labelling)
    (valuation : State → Atom → Prop) (A : List (FairnessConstraint Atom)) :
    TailInvariant valuation (S.assumptionFormula A) := by
  rw [S.assumptionFormula_spec]
  induction A with
  | nil => exact tailInvariant_top valuation
  | cons c A ih =>
      rw [List.foldr_cons]
      exact (tailInvariant_constraintFormula S valuation c).and ih

/-- A fairness assumption holds on the suffix of a sequence from any index `n` exactly when it
holds on the whole sequence. -/
theorem holds_assumptionFormula_shift_iff (S : FairPathSemantics lts initial labelling)
    (A : List (FairnessConstraint Atom)) (run : ℕ → State) (n : ℕ) :
    S.holds (shiftSeq run n) (S.assumptionFormula A) ↔ S.holds run (S.assumptionFormula A) := by
  rw [S.holds_spec, S.holds_spec]
  exact tailInvariant_assumptionFormula S S.valuation A run n

/-! ### Splicing a finite prefix onto a path -/

/-- The splice of `π` and `ρ` at index `n`: the states `π 0, …, π (n - 1)` followed by
`ρ 0, ρ 1, …`. The junction keeps one copy of `ρ 0`; for `n = 0` the splice is `ρ`. -/
def splice (π ρ : ℕ → State) (n i : ℕ) : State :=
  if i < n then π i else ρ (i - n)

/-- Before index `n` the splice follows `π`. -/
theorem splice_of_lt {π ρ : ℕ → State} {n i : ℕ} (h : i < n) : splice π ρ n i = π i := by
  simp [splice, h]

/-- From index `n` on the splice follows `ρ`, shifted back by `n`. -/
theorem splice_of_le {π ρ : ℕ → State} {n i : ℕ} (h : n ≤ i) :
    splice π ρ n i = ρ (i - n) := by
  simp [splice, Nat.not_lt.mpr h]

/-- At index `0` the splice is `ρ`. -/
theorem splice_zero (π ρ : ℕ → State) : splice π ρ 0 = ρ := by
  funext i
  rw [splice_of_le (Nat.zero_le i), Nat.sub_zero]

/-- The suffix of the splice from the junction index is `ρ`. -/
theorem shiftSeq_splice (π ρ : ℕ → State) (n : ℕ) : shiftSeq (splice π ρ n) n = ρ := by
  funext i
  change splice π ρ n (i + n) = ρ i
  rw [splice_of_le (Nat.le_add_left n i), Nat.add_sub_cancel]

/-- If `π` and `ρ` are infinite runs and `ρ` begins at the state `π n`, their splice at `n` is
an infinite run: the step into the junction is the step of `π` from index `n - 1` to `n`. -/
theorem omegaRun_splice {π ρ : ℕ → State} {n : ℕ} (hπ : lts.OmegaRun π)
    (hρ : lts.OmegaRun ρ) (hjoin : ρ 0 = π n) : lts.OmegaRun (splice π ρ n) := by
  intro i
  by_cases h1 : i + 1 < n
  · rw [splice_of_lt (by omega : i < n), splice_of_lt h1]
    exact hπ i
  · by_cases h2 : i < n
    · have hn : n = i + 1 := by omega
      rw [splice_of_lt h2, splice_of_le (by omega : n ≤ i + 1), hn, Nat.sub_self, hjoin, hn]
      exact hπ i
    · rw [splice_of_le (by omega : n ≤ i), splice_of_le (by omega : n ≤ i + 1),
        (by omega : i + 1 - n = i - n + 1)]
      exact hρ (i - n)

/-- The trace of a state sequence under a labelling: its label word `L(s₀) L(s₁) …`. -/
def trace (labelling : State → Set Atom) (run : ℕ → State) : ωSequence (Set Atom) :=
  ⟨fun i => labelling (run i)⟩

/-- The trace of a splice at `n` is the first `n` letters of the trace of `π` followed by the
trace of `ρ`. -/
theorem trace_splice (labelling : State → Set Atom) (π ρ : ℕ → State) (n : ℕ) :
    trace labelling (splice π ρ n) = (trace labelling π).take n ++ω trace labelling ρ := by
  apply ωSequence.ext
  intro i
  by_cases h : i < n
  · have hlen : i < ((trace labelling π).take n).length := by
      rw [ωSequence.length_take]
      exact h
    rw [ωSequence.get_append_left _ _ _ hlen, ωSequence.take_get]
    change labelling (splice π ρ n i) = labelling (π i)
    rw [splice_of_lt h]
  · have hlen : ((trace labelling π).take n).length ≤ i := by
      rw [ωSequence.length_take]
      omega
    rw [ωSequence.get_append_right' hlen, ωSequence.length_take]
    change labelling (splice π ρ n i) = labelling (ρ (i - n))
    rw [splice_of_le (by omega)]

/-! ### Realizable fairness and safety -/

/-- A fairness assumption `A` is realizable for a transition system when every state reachable
from an initial state, by zero or more transitions, begins a fair path: an infinite run on which
`A` holds, read from its first state. -/
def Realizable (S : FairPathSemantics lts initial labelling)
    (A : List (FairnessConstraint Atom)) : Prop :=
  ∀ s ∈ lts.reachableFrom initial, ∃ run ∈ S.fairPaths A, run 0 = s

/-- Every suffix of a fair path is a fair path. -/
theorem shiftSeq_mem_fairPaths (S : FairPathSemantics lts initial labelling)
    {A : List (FairnessConstraint Atom)} {run : ℕ → State} (h : run ∈ S.fairPaths A) (n : ℕ) :
    shiftSeq run n ∈ S.fairPaths A := by
  obtain ⟨hpath, hA⟩ := (S.fairPaths_spec A run).mp h
  have hrun := (S.paths_spec run).mp hpath
  refine (S.fairPaths_spec A _).mpr ⟨(S.paths_spec _).mpr fun i => ?_,
    (holds_assumptionFormula_shift_iff S A run n).mpr hA⟩
  change ∃ label, lts.Tr (run (i + n)) label (run (i + 1 + n))
  rw [(by omega : i + 1 + n = i + n + 1)]
  exact hrun (i + n)

/-- A finite run prefix followed by a fair path is a fair path: if `π` is an infinite run and
`ρ` a fair path beginning at `π n`, the splice of `π` and `ρ` at `n` is a fair path. -/
theorem splice_mem_fairPaths (S : FairPathSemantics lts initial labelling)
    {A : List (FairnessConstraint Atom)} {π ρ : ℕ → State} {n : ℕ} (hπ : lts.OmegaRun π)
    (hρ : ρ ∈ S.fairPaths A) (hjoin : ρ 0 = π n) : splice π ρ n ∈ S.fairPaths A := by
  obtain ⟨hpath, hA⟩ := (S.fairPaths_spec A ρ).mp hρ
  refine (S.fairPaths_spec A _).mpr
    ⟨(S.paths_spec _).mpr (omegaRun_splice hπ ((S.paths_spec ρ).mp hpath) hjoin), ?_⟩
  rw [← holds_assumptionFormula_shift_iff S A _ n, shiftSeq_splice]
  exact hA

/-- If the traces of all initial paths lie in a set `P` of label words, so do the traces of all
fair initial paths. No realizability, safety or terminal-state hypothesis is needed. -/
theorem trace_mem_of_fair_of_forall (S : FairPathSemantics lts initial labelling)
    (A : List (FairnessConstraint Atom)) (P : ωLanguage (Set Atom))
    (h : ∀ run ∈ S.initialPaths, trace labelling run ∈ P) :
    ∀ run ∈ S.initialPaths, run ∈ S.fairPaths A → trace labelling run ∈ P :=
  fun run hinit _ => h run hinit

/-- Realizable fairness preserves linear-time safety, for a property given by bad prefixes.
Let `S` be a fair-path semantics for a labelled transition system with initial states `initial`
and labelling `labelling`, let `A` be a fairness assumption realizable for it (every state
reachable from an initial state begins a fair path), and let `P` be a set of infinite label
words such that every word outside `P` has a finite prefix none of whose infinite extensions
lies in `P`. Then the traces of all initial paths lie in `P` if and only if the traces of all
fair initial paths do. `P` need not be the language of an LTL formula, and no terminal-state
hypothesis is used. -/
theorem forall_trace_mem_iff_fair_of_badPrefix (S : FairPathSemantics lts initial labelling)
    {A : List (FairnessConstraint Atom)} (hA : Realizable S A) {P : ωLanguage (Set Atom)}
    (hP : ∀ xs : ωSequence (Set Atom), xs ∉ P → ∃ n, ∀ ys, xs.take n ++ω ys ∉ P) :
    (∀ run ∈ S.initialPaths, trace labelling run ∈ P) ↔
      ∀ run ∈ S.initialPaths, run ∈ S.fairPaths A → trace labelling run ∈ P := by
  refine ⟨trace_mem_of_fair_of_forall S A P, fun h π hπ => ?_⟩
  by_contra hbad
  obtain ⟨n, hn⟩ := hP _ hbad
  obtain ⟨hpath, hπ0⟩ := (S.initialPaths_spec π).mp hπ
  have hπrun := (S.paths_spec π).mp hpath
  have hreach : π n ∈ lts.reachableFrom initial :=
    ⟨π 0, hπ0, LTS.canReach_omegaRun_apply hπrun n⟩
  obtain ⟨ρ, hρ, hjoin⟩ := hA (π n) hreach
  have hfair : splice π ρ n ∈ S.fairPaths A := splice_mem_fairPaths S hπrun hρ hjoin
  have hstart : splice π ρ n 0 ∈ initial := by
    rcases Nat.eq_zero_or_pos n with hn0 | hpos
    · rw [hn0, splice_zero, hjoin, hn0]
      exact hπ0
    · rw [splice_of_lt hpos]
      exact hπ0
  have hinit : splice π ρ n ∈ S.initialPaths :=
    (S.initialPaths_spec _).mpr ⟨((S.fairPaths_spec A _).mp hfair).1, hstart⟩
  have hmem := h _ hinit hfair
  rw [trace_splice] at hmem
  exact hn _ hmem

/-- **Realizable fairness preserves linear-time safety.** Let `S` be a fair-path semantics for a
labelled transition system with initial states `initial` and labelling `labelling`, let `A` be
a fairness assumption realizable for it (every state reachable from an initial state, by zero or
more transitions, begins a fair path), and let `P` be a safety property of infinite label words
(`Cslib.ωLanguage.IsSafety`; by `Cslib.ωLanguage.isSafety_iff`, every word outside `P` has a
bad prefix). Then the traces of all initial paths lie in `P` if and only if the traces of all
fair initial paths do. `P` need not be the language of an LTL formula, and no terminal-state
hypothesis is used.

Sources: C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, §3.5.3,
Definition 3.54 and Theorem 3.55 (the action-based version); J.-P. Katoen, *Model Checking*,
Lecture 14: Fairness, RWTH Aachen, 2019, slides 19–21, and Lecture 3: Safety and Liveness
Properties, slides 5 and 22. -/
theorem forall_trace_mem_iff_fair (S : FairPathSemantics lts initial labelling)
    {A : List (FairnessConstraint Atom)} (hA : Realizable S A) {P : ωLanguage (Set Atom)}
    (hP : P.IsSafety) :
    (∀ run ∈ S.initialPaths, trace labelling run ∈ P) ↔
      ∀ run ∈ S.initialPaths, run ∈ S.fairPaths A → trace labelling run ∈ P :=
  forall_trace_mem_iff_fair_of_badPrefix S hA ((ωLanguage.isSafety_iff P).mp hP)

end Cslib.LTL.Fairness
