/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Countable.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Defs

/-!
# Pointwise truth of finite HyperMTL matrices
-/

@[expose] public section

namespace WantedExt.Logic.HyperMTLMatrixSatWanted

open Set

universe u v

/-- **Finite timed word.** A finite timed word over a finite set $AP$ of atomic propositions is
a finite sequence $\rho = ((\sigma_i, \tau_i))_{i=1}^n$ with $n \ge 0$, labels
$\sigma_i \subseteq AP$, and timestamps $\tau_i \ge 0$ satisfying $\tau_i < \tau_j$ whenever
$i < j$. -/
structure TimedWord (AP : Type u) [Fintype AP] where
  len : ℕ
  label : Fin len → Finset AP
  time : Fin len → ℝ
  nonneg : ∀ i, 0 ≤ time i
  strict : ∀ i j, i < j → time i < time j

/-- **MTL interval.** An interval $I \subseteq \mathbb{R}_{\ge 0}$ containing more than one
point, with endpoints in $\mathbb{Z}_{\ge 0} \cup \{\infty\}$: a lower endpoint $lo \in \mathbb{N}$
that is open or closed, and an upper endpoint that is either some $hi \in \mathbb{N}$, open or
closed, or $\infty$. Validity is $lo < hi$ (vacuous at $\infty$), which guarantees more than
one point. -/
structure MTLInterval where
  lo : ℕ
  loClosed : Bool
  hi : Option ℕ
  hiClosed : Bool
  valid : ∀ n, hi = some n → lo < n

/-- **Membership in an MTL interval.** A time $t$ lies in $I$ when it clears the lower endpoint
($lo \le t$ if closed, $lo < t$ if open) and the upper endpoint ($t \le hi$ or $t < hi$ when
finite, no condition at $\infty$). -/
def MTLInterval.mem (I : MTLInterval) (t : ℝ) : Prop :=
  (if I.loClosed then (I.lo : ℝ) ≤ t else (I.lo : ℝ) < t) ∧
    match I.hi with
    | none => True
    | some n => if I.hiClosed then t ≤ (n : ℝ) else t < (n : ℝ)

/-- **Finite HyperMTL matrix.** A matrix in negation normal form over atomic propositions $AP$
and trace variables $V$: literals $\top$, $\bot$, $\top_\pi$, $\bot_\pi$, $p_\pi$ and
$\lnot p_\pi$ with $p \in AP$ and $\pi \in V$, closed under conjunction, disjunction, and the
binary temporal operators $\mathsf{U}_I$, $\mathsf{S}_I$, $\widetilde{\mathsf{U}}_I$ and
$\widetilde{\mathsf{S}}_I$ with MTL intervals $I$. -/
inductive HyperMTLMatrix (AP : Type u) (V : Type v) : Type (max u v) where
  | top : HyperMTLMatrix AP V
  | bot : HyperMTLMatrix AP V
  | topAt (π : V) : HyperMTLMatrix AP V
  | botAt (π : V) : HyperMTLMatrix AP V
  | atom (p : AP) (π : V) : HyperMTLMatrix AP V
  | natom (p : AP) (π : V) : HyperMTLMatrix AP V
  | and (α β : HyperMTLMatrix AP V) : HyperMTLMatrix AP V
  | or (α β : HyperMTLMatrix AP V) : HyperMTLMatrix AP V
  | until (α β : HyperMTLMatrix AP V) (I : MTLInterval) : HyperMTLMatrix AP V
  | since (α β : HyperMTLMatrix AP V) (I : MTLInterval) : HyperMTLMatrix AP V
  | dualUntil (α β : HyperMTLMatrix AP V) (I : MTLInterval) : HyperMTLMatrix AP V
  | dualSince (α β : HyperMTLMatrix AP V) (I : MTLInterval) : HyperMTLMatrix AP V

/-- **Variables of a matrix.** The set of trace variables occurring in a matrix: empty for
$\top$ and $\bot$, the singleton $\{\pi\}$ for the indexed literals, and the union of both
sides for conjunctions, disjunctions and temporal operators. -/
def HyperMTLMatrix.vars {AP : Type u} {V : Type v} :
    HyperMTLMatrix AP V → Set V
  | .top | .bot => ∅
  | .topAt π | .botAt π => {π}
  | .atom _ π | .natom _ π => {π}
  | .and α β | .or α β => α.vars ∪ β.vars
  | .until α β _ | .since α β _ | .dualUntil α β _ | .dualSince α β _ =>
    α.vars ∪ β.vars

/-- **Event times of one assigned trace.** For an assigned variable $\pi$,
$E_\pi = E(\Pi(\pi))$ is the set of event times of the word $\Pi(\pi)$; unassigned variables
contribute nothing. -/
def traceEvents {AP : Type u} [Fintype AP] {V : Type v}
    (assign : V → Option (TimedWord AP)) (π : V) : Set ℝ :=
  { t | ∃ ρ, assign π = some ρ ∧ ∃ i : Fin ρ.len, ρ.time i = t }

/-- **Event times of all assigned traces.** $E = \bigcup_\rho E(\rho)$ over the words $\rho$ in
the range of $\Pi$; in particular $E$ is empty for the empty assignment. -/
def assignedEvents {AP : Type u} [Fintype AP] {V : Type v}
    (assign : V → Option (TimedWord AP)) : Set ℝ :=
  { t | ∃ π ρ, assign π = some ρ ∧ ∃ i : Fin ρ.len, ρ.time i = t }

-- Assigned event times are nonnegative: every event time in `assignedEvents` satisfies
-- `0 ≤ u`. This helper stays public because the `until`, `since`, `dualUntil` and
-- `dualSince` clauses of `hyperMTLMatrixSat` pass it by name to the recursive calls.
theorem assignedEvents_nonneg {AP : Type u} [Fintype AP] {V : Type v}
    {assign : V → Option (TimedWord AP)} {u : ℝ}
    (hu : u ∈ assignedEvents assign) : 0 ≤ u := by
  unfold assignedEvents at hu
  obtain ⟨π, ρ, hπ, i, hi⟩ := hu
  rw [← hi]
  exact ρ.nonneg i

/-- **Pointwise truth of finite HyperMTL matrices.** Let $AP$ be a finite set of atomic
propositions and $V$ an infinite supply of trace variables. For a set $T$ of finite timed
words, a partial trace assignment $\Pi$ defined on every variable of the matrix $\psi$, and a
time $t \ge 0$, the relation $(T, t) \models^\Pi \psi$ holds exactly when the following clauses
say so. The literal $\top$ holds iff $t \in E$ and $\bot$ iff $t \notin E$, where $E$ collects
the event times of all assigned words; $\top_\pi$ and $\bot_\pi$ compare $t$ against the event
times $E_\pi$ of $\Pi(\pi)$ instead. The literal $p_\pi$ holds iff $\Pi(\pi)$ has an event at
$t$ whose label contains $p$, and $\lnot p_\pi$ iff it has an event at $t$ whose label omits
$p$. Conjunction and disjunction are as usual. For the until operators the candidates are the
$u \in E$ with $u > t$ and $u - t \in I$, and for the since operators those with $u < t$ and
$t - u \in I$; the intervening times of a candidate $u$ are the members of $E$ strictly
between $t$ and $u$. Then $\alpha \mathbin{\mathsf{U}}_I \beta$ and
$\alpha \mathbin{\mathsf{S}}_I \beta$ hold iff some candidate satisfies $\beta$ while every
intervening time satisfies $\alpha$, whereas the duals
$\alpha \mathbin{\widetilde{\mathsf{U}}}_I \beta$ and
$\alpha \mathbin{\widetilde{\mathsf{S}}}_I \beta$ hold iff every candidate satisfies $\beta$ or
has an intervening time satisfying $\alpha$. All operand evaluations use the same $T$ and
$\Pi$.

Source: H.-M. Ho, R. Zhou and T. M. Jones, "On Verifying Timed Hyperproperties", TIME 2019,
LIPIcs 147, article 20, doi:10.4230/LIPIcs.TIME.2019.20, §2.
https://doi.org/10.4230/LIPIcs.TIME.2019.20 -/
public def_wanted hyperMTLMatrixSat (AP : Type u) [Fintype AP] (V : Type v) [Infinite V] :
    { Sat : (T : Set (TimedWord AP)) → (assign : V → Option (TimedWord AP)) →
        (t : ℝ) → (ht : 0 ≤ t) → (ψ : HyperMTLMatrix AP V) →
        (∀ π ∈ ψ.vars, ∃ ρ, assign π = some ρ) → Prop //
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (hvars : ∀ π ∈ (HyperMTLMatrix.top : HyperMTLMatrix AP V).vars,
          ∃ ρ, assign π = some ρ),
        Sat T assign t ht HyperMTLMatrix.top hvars ↔ t ∈ assignedEvents assign) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (hvars : ∀ π ∈ (HyperMTLMatrix.bot : HyperMTLMatrix AP V).vars,
          ∃ ρ, assign π = some ρ),
        Sat T assign t ht HyperMTLMatrix.bot hvars ↔ t ∉ assignedEvents assign) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (π : V)
        (hvars : ∀ π' ∈ (HyperMTLMatrix.topAt π).vars, ∃ ρ, assign π' = some ρ),
        Sat T assign t ht (HyperMTLMatrix.topAt π) hvars ↔ t ∈ traceEvents assign π) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (π : V)
        (hvars : ∀ π' ∈ (HyperMTLMatrix.botAt π).vars, ∃ ρ, assign π' = some ρ),
        Sat T assign t ht (HyperMTLMatrix.botAt π) hvars ↔ t ∉ traceEvents assign π) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (p : AP) (π : V)
        (hvars : ∀ π' ∈ (HyperMTLMatrix.atom p π).vars, ∃ ρ, assign π' = some ρ),
        Sat T assign t ht (HyperMTLMatrix.atom p π) hvars ↔
          ∃ (ρ : TimedWord AP) (_ : assign π = some ρ) (i : Fin ρ.len),
            ρ.time i = t ∧ p ∈ ρ.label i) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (p : AP) (π : V)
        (hvars : ∀ π' ∈ (HyperMTLMatrix.natom p π).vars, ∃ ρ, assign π' = some ρ),
        Sat T assign t ht (HyperMTLMatrix.natom p π) hvars ↔
          ∃ (ρ : TimedWord AP) (_ : assign π = some ρ) (i : Fin ρ.len),
            ρ.time i = t ∧ p ∉ ρ.label i) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (α β : HyperMTLMatrix AP V)
        (hvars : ∀ π ∈ (α.and β).vars, ∃ ρ, assign π = some ρ),
        Sat T assign t ht (α.and β) hvars ↔
          Sat T assign t ht α (fun π hπ => hvars π (mem_union_left β.vars hπ)) ∧
          Sat T assign t ht β (fun π hπ => hvars π (mem_union_right α.vars hπ))) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (α β : HyperMTLMatrix AP V)
        (hvars : ∀ π ∈ (α.or β).vars, ∃ ρ, assign π = some ρ),
        Sat T assign t ht (α.or β) hvars ↔
          Sat T assign t ht α (fun π hπ => hvars π (mem_union_left β.vars hπ)) ∨
          Sat T assign t ht β (fun π hπ => hvars π (mem_union_right α.vars hπ))) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (α β : HyperMTLMatrix AP V) (I : MTLInterval)
        (hvars : ∀ π ∈ (α.until β I).vars, ∃ ρ, assign π = some ρ),
        Sat T assign t ht (α.until β I) hvars ↔
          ∃ (u : ℝ) (hu : u ∈ assignedEvents assign),
            t < u ∧ I.mem (u - t) ∧
            Sat T assign u (assignedEvents_nonneg hu) β
              (fun π hπ => hvars π (mem_union_right α.vars hπ)) ∧
            ∀ (v : ℝ) (hv : v ∈ assignedEvents assign),
              t < v → v < u →
              Sat T assign v (assignedEvents_nonneg hv) α
                (fun π hπ => hvars π (mem_union_left β.vars hπ))) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (α β : HyperMTLMatrix AP V) (I : MTLInterval)
        (hvars : ∀ π ∈ (α.since β I).vars, ∃ ρ, assign π = some ρ),
        Sat T assign t ht (α.since β I) hvars ↔
          ∃ (u : ℝ) (hu : u ∈ assignedEvents assign),
            u < t ∧ I.mem (t - u) ∧
            Sat T assign u (assignedEvents_nonneg hu) β
              (fun π hπ => hvars π (mem_union_right α.vars hπ)) ∧
            ∀ (v : ℝ) (hv : v ∈ assignedEvents assign),
              u < v → v < t →
              Sat T assign v (assignedEvents_nonneg hv) α
                (fun π hπ => hvars π (mem_union_left β.vars hπ))) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (α β : HyperMTLMatrix AP V) (I : MTLInterval)
        (hvars : ∀ π ∈ (α.dualUntil β I).vars, ∃ ρ, assign π = some ρ),
        Sat T assign t ht (α.dualUntil β I) hvars ↔
          ∀ (u : ℝ) (hu : u ∈ assignedEvents assign),
            t < u → I.mem (u - t) →
            Sat T assign u (assignedEvents_nonneg hu) β
              (fun π hπ => hvars π (mem_union_right α.vars hπ)) ∨
            ∃ (v : ℝ) (hv : v ∈ assignedEvents assign),
              t < v ∧ v < u ∧
              Sat T assign v (assignedEvents_nonneg hv) α
                (fun π hπ => hvars π (mem_union_left β.vars hπ))) ∧
      (∀ (T : Set (TimedWord AP)) (assign : V → Option (TimedWord AP)) (t : ℝ) (ht : 0 ≤ t)
        (α β : HyperMTLMatrix AP V) (I : MTLInterval)
        (hvars : ∀ π ∈ (α.dualSince β I).vars, ∃ ρ, assign π = some ρ),
        Sat T assign t ht (α.dualSince β I) hvars ↔
          ∀ (u : ℝ) (hu : u ∈ assignedEvents assign),
            u < t → I.mem (t - u) →
            Sat T assign u (assignedEvents_nonneg hu) β
              (fun π hπ => hvars π (mem_union_right α.vars hπ)) ∨
            ∃ (v : ℝ) (hv : v ∈ assignedEvents assign),
              u < v ∧ v < t ∧
              Sat T assign v (assignedEvents_nonneg hv) α
                (fun π hπ => hvars π (mem_union_left β.vars hπ))) }

end WantedExt.Logic.HyperMTLMatrixSatWanted
