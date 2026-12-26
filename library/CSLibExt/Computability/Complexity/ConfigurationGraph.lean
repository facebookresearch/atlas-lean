/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Cslib.Computability.Machines.Turing.MultiTape.TapeLemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Configuration graph of a space-bounded machine

The configurations of a multi-tape Turing machine on the inputs of a given length, and its
configuration graph `G_{M,x}` on an input `x` for a space bound `S`, for CSLib's nondeterministic
machines `Turing.MultiTapeNTM`. A deterministic machine is one whose transition relation relates
every state and tuple of read symbols to exactly one action
(`Turing.MultiTapeNTM.IsDeterministic`).

* `Configuration`: the position of the input head and a `Turing.Storage` (state, work tapes and
  work heads). These are the values of `Turing.Cfg.core`, which forgets the write-only output tape.
* `UsesAtMost`: a configuration uses at most `s` work-tape cells.
* `Vertex`, `configGraph`: the vertices and the edges of `G_{M,x}`.
* `startConfiguration`, `acceptConfiguration`: `C^x_start` and `C_accept`.
* `branchingBound`: the branching bound of a transition relation.

CSLib counts the space of a run by the work-tape cells that its heads visit; its work tapes are
infinite in both directions and every work head starts on cell `0`, so the cells visited on a tape
form an interval containing `0`. Accordingly, a configuration uses at most `s` cells when on each
work tape an interval of cells containing `0` contains the head and every non-blank cell, and these
intervals have at most `s` cells in total. The last configuration of a computation path uses at
most as many cells as the path visits (`usesAtMost_core_last`). Cell `0` of a work tape takes the
place of the leftmost cell of a tape that is infinite to the right only.

The vertices are all the configurations that use at most `S(|x|)` cells, reachable or not, and the
edges are CSLib's steps from running configurations (`Turing.MultiTapeNTM.runningStepRel`). So a
halted vertex has no outgoing edge, and neither has a running vertex all of whose successors use
more than `S(|x|)` cells. For a deterministic machine, every vertex has out-degree at most one
(`encard_adj_le_one`), halted vertices have out-degree zero (`encard_adj_eq_zero_of_halted`), and
when the machine runs in space `S`, a vertex reachable from `C^x_start` has out-degree zero only if
it is halted (`state_eq_none_of_encard_adj_eq_zero`). For every machine, the out-degree is at most
the branching bound (`encard_adj_le_branchingBound`), which is finite for finitely many states and
symbols (`branchingBound_ne_top`). With finitely many states and symbols, the configurations on
inputs of length `n` that use at most `s ≥ ⌈log₂ n⌉` cells number at most `2 ^ (c * max s 1)`, for
a constant `c` that depends only on the number of work tapes, the symbols and the states
(`exists_encard_vertex_le`).

## References

* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of 2007-01-08,
  <https://theory.cs.princeton.edu/complexity/>, Section 4.1.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.ConfigurationGraph

open Turing

variable {k : ℕ} {Symbol State : Type*}

/-! ### Configurations and the configuration graph -/

/-- **Configurations of a multi-tape Turing machine.** Let $k, n \in \mathbb{N}$, let $\Gamma$ be a
set of tape symbols, to which a blank symbol $\square \notin \Gamma$ is added, and let $Q$ be a set
of states, to which a halting state $q_{\mathrm{halt}} \notin Q$ is added. A configuration of a
Turing machine with a read-only input tape, $k$ work tapes, tape symbols $\Gamma$ and states $Q$,
on inputs of length $n$, is a pair $(h, m)$ of the position $h \in \{0, \dots, n + 1\}$ of the
input head, where positions $1, \dots, n$ hold the input and positions $0$ and $n + 1$ are blank,
and the machine's storage $m$, which consists of its state $q \in Q \cup \{q_{\mathrm{halt}}\}$,
the contents $w_i : \mathbb{Z} \to \Gamma \cup \{\square\}$ of each work tape $i < k$ and the
position $p_i \in \mathbb{Z}$ of each work head.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 records in a configuration the non-blank contents of all the tapes of the machine; these
configurations leave out the input word, which is fixed, and the output tape. -/
abbrev Configuration (k : ℕ) (Symbol State : Type*) (n : ℕ) : Type _ :=
  Fin (n + 2) × Storage Symbol State k

/-- **Configurations that use at most $s$ work-tape cells.** Let $C$ be a configuration with work
heads at positions $p_i$ and work-tape contents $w_i$ for $i < k$, and let $s \in \mathbb{N}$. Then
$C$ uses at most $s$ work-tape cells if there are integers $a_i \le 0 \le b_i$ for $i < k$ such
that $a_i \le p_i \le b_i$, $a_i \le z \le b_i$ for every cell $z \in \mathbb{Z}$ with $w_i(z)$ not
blank, and the intervals $\{a_i, \dots, b_i\}$ have at most $s$ cells in total:
$\sum_{i < k} (b_i - a_i + 1) \le s$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Definition 4.1 counts the locations of the read/write tapes that are non-blank at some point of a
run; the cells here follow CSLib, which counts the work-tape cells that the heads visit. -/
def UsesAtMost {n : ℕ} (C : Configuration k Symbol State n) (s : ℕ) : Prop :=
  ∃ a b : Fin k → ℤ, ∑ i, (Finset.Icc (a i) (b i)).card ≤ s ∧
    ∀ i, 0 ∈ Finset.Icc (a i) (b i) ∧ C.2.workTapePos i ∈ Finset.Icc (a i) (b i) ∧
      ∀ z, C.2.workTapes i z ≠ none → z ∈ Finset.Icc (a i) (b i)

/-- **Vertices of a configuration graph.** For $k, n, s \in \mathbb{N}$, a set $\Gamma$ of tape
symbols and a set $Q$ of states, the vertices are the configurations of a Turing machine with $k$
work tapes, tape symbols $\Gamma$ and states $Q$ on inputs of length $n$ (the position of the input
head, the state, the contents of the work tapes and the positions of the work heads) that use at
most $s$ work-tape cells: there are intervals of cells, one on each work tape, each containing cell
$0$, the head and every non-blank cell of its tape, with at most $s$ cells in total.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 takes as vertices the configurations reachable from $C^x_{\mathrm{start}}$; here the
vertices are all the configurations that use at most $s$ work-tape cells. -/
abbrev Vertex (k : ℕ) (Symbol State : Type*) (n s : ℕ) : Type _ :=
  {C : Configuration k Symbol State n // UsesAtMost C s}

/-- **Configuration graph.** Let $M$ be a nondeterministic multi-tape Turing machine with $k$ work
tapes, let $S : \mathbb{N} \to \mathbb{N}$ and let $x$ be an input word. The configuration graph
$G_{M,x}$ is the directed graph whose vertices are the configurations on inputs of length $|x|$ that
use at most $S(|x|)$ work-tape cells (there are intervals of cells, one on each work tape, each
containing cell $0$, the head and every non-blank cell of its tape, with at most $S(|x|)$ cells in
total), with an edge from $C$ to $C'$ when $C'$ is reached from $C$ in one step of $M$ on $x$: there
are full configurations $c$ and $c'$ of $M$ on $x$, which also record the contents of the output
tape, that are $C$ and $C'$ once the output tape is left out, such that $c$ is not in the halting
state and $c' = a(c)$ for an action $a$ that the transition relation of $M$ relates to the state of
$c$, the symbol under its input head, read from $x$, and the symbols under its work heads; here
$a(c)$ is $c$ after the input-head move, the work-tape writes and head moves, the output symbol, if
any, and the next state that $a$ prescribes.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 takes as vertices the configurations reachable from $C^x_{\mathrm{start}}$; here the
vertices are all the configurations that use at most $S(|x|)$ work-tape cells. -/
def configGraph (M : MultiTapeNTM k Symbol State) (S : ℕ → ℕ) (x : List Symbol) :
    Digraph (Vertex k Symbol State x.length (S x.length)) where
  Adj C C' := ∃ c c' : Cfg k Symbol State x, c.core = C.1 ∧ c'.core = C'.1 ∧
    (c, c') ∈ M.runningStepRel x

/-- **Start configuration.** For a nondeterministic multi-tape Turing machine $M$ and an input word
$x$, the start configuration $C^x_{\mathrm{start}}$ is the initial configuration of $M$ on $x$
without its output tape: the initial state of $M$, the input head on position $1$, every work tape
blank and every work head on cell $0$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4. -/
def startConfiguration (M : MultiTapeNTM k Symbol State) (x : List Symbol) :
    Configuration k Symbol State x.length :=
  (M.initCfg x).core

/-- **Accepting configuration.** For $k, n \in \mathbb{N}$, the accepting configuration
$C_{\mathrm{accept}}$ on inputs of length $n$ is the configuration in the halting state with the
input head on position $0$, the blank cell left of the input, every work tape blank and every work
head on cell $0$, the cell on which it starts.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 modifies the machine to erase its work tapes before halting and calls
$C_{\mathrm{accept}}$ the single configuration on which it halts with output $1$; the source does
not fix the positions of the heads. -/
def acceptConfiguration (k : ℕ) (Symbol State : Type*) (n : ℕ) :
    Configuration k Symbol State n :=
  (0, ⟨none, fun _ _ => none, fun _ => 0⟩)

/-- **Branching bound of a transition relation.** For a nondeterministic multi-tape Turing machine
$M$ with transition relation $\delta$, the branching bound is
$\sup_{q, \sigma, \tau} |\{a \mid \delta(q, \sigma, \tau, a)\}| \in \mathbb{N} \cup \{\infty\}$,
the supremum, over the states $q$, the symbols $\sigma$ under the input head and the tuples $\tau$
of symbols under the work heads, of the number of actions $a$ that $\delta$ relates to
$(q, \sigma, \tau)$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4. The
source defines no branching bound: its nondeterministic machines have two transition functions, and
Section 4.1 bounds the out-degree of their configuration graphs by two. -/
noncomputable def branchingBound (M : MultiTapeNTM k Symbol State) : ℕ∞ :=
  ⨆ (q : State) (σ : Option Symbol) (τ : Fin k → Option Symbol),
    {a : Action k Symbol State | M.Tr q σ τ a}.encard

/-! ### Cells in use -/

theorem UsesAtMost.mono {n : ℕ} {C : Configuration k Symbol State n} {s s' : ℕ}
    (h : UsesAtMost C s) (hs : s ≤ s') : UsesAtMost C s' :=
  let ⟨a, b, hsum, hab⟩ := h
  ⟨a, b, hsum.trans hs, hab⟩

/-- The positions that a work head visits along a run path form an interval. -/
private theorem Icc_subset_visitedByTapeHead {M : MultiTapeNTM k Symbol State} {x : List Symbol}
    (p : M.RunPath x) (i : Fin k) (hne : (p.visitedByTapeHead i).Nonempty) :
    Finset.Icc ((p.visitedByTapeHead i).min' hne) ((p.visitedByTapeHead i).max' hne) ⊆
      p.visitedByTapeHead i := by
  -- every visited position `z` is joined to the start position by visited positions
  have hjoin : ∀ z ∈ p.visitedByTapeHead i,
      Finset.uIcc (p.head.workTapePos i) z ⊆ p.visitedByTapeHead i := by
    intro z hz
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hz
    have h := (MultiTapeNTM.RunPath.uIcc_workTapePos_subset_visitedByTapeHead (p.take n) i).trans
      (p.visitedByTapeHead_take_subset n i)
    rwa [RelSeries.head_take, RelSeries.last_take] at h
  intro y hy
  rw [Finset.mem_Icc] at hy
  rcases le_total y (p.head.workTapePos i) with hy0 | hy0
  · exact hjoin _ (Finset.min'_mem _ hne) (Finset.mem_uIcc'.mpr (.inr ⟨hy.1, hy0⟩))
  · exact hjoin _ (Finset.max'_mem _ hne) (Finset.mem_uIcc'.mpr (.inl ⟨hy0, hy.2⟩))

/-- **The last configuration of a computation path uses at most the cells the path visits.** Let
$M$ be a nondeterministic multi-tape Turing machine and $x$ an input word. Let a computation path of
$M$ on $x$ be given, and let $s$ be the total, over the work tapes, of the number of cells that the
work head of the tape visits along the path. Then the last configuration of the path, without the
output tape, uses at most $s$ work-tape cells: there are intervals of cells, one on each work tape,
each containing cell $0$, the head and every non-blank cell of its tape, with at most $s$ cells in
total. -/
theorem usesAtMost_core_last {M : MultiTapeNTM k Symbol State} {x : List Symbol}
    (p : M.ComputationPath x) : UsesAtMost p.last.core p.space := by
  let r : M.RunPath x := p.toRunPath
  have hhead : ∀ i, r.head.workTapePos i = 0 := fun i => by
    change p.toRunPath.head.workTapePos i = 0
    rw [p.head_eq]
    rfl
  have h0 : ∀ i, (0 : ℤ) ∈ r.visitedByTapeHead i := fun i =>
    (MultiTapeNTM.RunPath.mem_visitedByTapeHead _).mpr ⟨_, RelSeries.head_mem _, hhead i⟩
  have hne : ∀ i, (r.visitedByTapeHead i).Nonempty := fun i => ⟨0, h0 i⟩
  refine ⟨fun i => (r.visitedByTapeHead i).min' (hne i),
    fun i => (r.visitedByTapeHead i).max' (hne i), ?_, fun i => ⟨?_, ?_, fun z hz => ?_⟩⟩
  · exact Finset.sum_le_sum fun i _ =>
      Finset.card_le_card (Icc_subset_visitedByTapeHead r i (hne i))
  · exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ (h0 i), Finset.le_max' _ _ (h0 i)⟩
  · have hl : p.last.workTapePos i ∈ r.visitedByTapeHead i :=
      (MultiTapeNTM.RunPath.mem_visitedByTapeHead _).mpr ⟨_, RelSeries.last_mem _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hl, Finset.le_max' _ _ hl⟩
  · have hz' : z ∈ r.visitedByTapeHead i :=
      MultiTapeNTM.RunPath.mem_visitedByTapeHead_of_workTapes_ne r
        (by change p.toRunPath.last.workTapes i z ≠ p.toRunPath.head.workTapes i z
            rw [p.head_eq]
            exact hz)
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hz', Finset.le_max' _ _ hz'⟩

/-- A configuration that uses at most `s` work-tape cells fits in the window `[-s, s]` on every
work tape. -/
private theorem fitsIn_of_usesAtMost {n s : ℕ} {C : Configuration k Symbol State n}
    (h : UsesAtMost C s) : C.2.FitsIn fun _ => s := by
  obtain ⟨a, b, hsum, hab⟩ := h
  have hwin : ∀ i, ∀ z ∈ Finset.Icc (a i) (b i), z.natAbs ≤ s := fun i z hz => by
    have hle : (Finset.Icc (a i) (b i)).card ≤ s :=
      (Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)).trans hsum
    have h0 := (hab i).1
    rw [Int.card_Icc] at hle
    rw [Finset.mem_Icc] at hz h0
    omega
  exact ⟨fun i => hwin i _ (hab i).2.1, fun i z hz => hwin i z ((hab i).2.2 z hz)⟩

/-- **Number of configurations that use at most $s$ cells.** Let $k \in \mathbb{N}$, let $\Gamma$
be a finite set of tape symbols and let $Q$ be a finite set of states. There is $c \in \mathbb{N}$
such that for all $n, s \in \mathbb{N}$ with $\lceil \log_2 n \rceil \le s$ if $n \ge 1$ (and no
condition if $n = 0$), there are at most $2^{c \max(s, 1)}$ configurations of a Turing machine with
$k$ work tapes, tape symbols $\Gamma$ and states $Q$ on inputs of length $n$ (the position of the
input head, the state, the contents of the work tapes and the positions of the work heads) that use
at most $s$ work-tape cells, that is, for which there are intervals of cells, one on each work
tape, each containing cell $0$, the head and every non-blank cell of its tape, with at most $s$
cells in total. These are the vertices of a configuration graph $G_{M,x}$ with $|x| = n$ for a
space bound $S$ with $S(n) = s$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4. Claim 4.4
bounds by $2^{c S(n)}$ the number of vertices of the configuration graph of the source, whose
vertices are the configurations reachable from $C^x_{\mathrm{start}}$; the bound $2^{c \max(s, 1)}$
for all the configurations that use at most $s$ cells, which also holds for $s = 0$, is derived
here. -/
theorem exists_encard_vertex_le (k : ℕ) (Symbol State : Type*) [Finite Symbol] [Finite State] :
    ∃ c : ℕ, ∀ n s : ℕ, Nat.clog 2 n ≤ s →
      ENat.card (Vertex k Symbol State n s) ≤ 2 ^ (c * max s 1) := by
  have := Fintype.ofFinite Symbol
  have := Fintype.ofFinite State
  set B := storageBoundBase Symbol State k
  set E := storageBoundExp Symbol k * k
  refine ⟨3 + B + E, fun n s hs => ?_⟩
  -- the vertices inject into the input-head positions times the storages fitting in `[-s, s]`
  have hcard : ENat.card (Vertex k Symbol State n s) ≤
      ((n + 2) * storageBound Symbol State k (k * s) : ℕ) := by
    calc ENat.card (Vertex k Symbol State n s)
        = {C : Configuration k Symbol State n | UsesAtMost C s}.encard := rfl
      _ ≤ ((Set.univ : Set (Fin (n + 2))) ×ˢ
            {m : Storage Symbol State k | m.FitsIn fun _ => s}).encard :=
          Set.encard_le_encard fun C hC => ⟨Set.mem_univ _, fitsIn_of_usesAtMost hC⟩
      _ ≤ ((n + 2 : ℕ) : ℕ∞) * storageBound Symbol State k (k * s) := by
          rw [Set.encard_prod, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
          gcongr
          exact encard_fitsIn_le (by simp)
      _ = ((n + 2) * storageBound Symbol State k (k * s) : ℕ) := by push_cast; rfl
  refine hcard.trans ?_
  -- the bound in `ℕ`, from `n ≤ 2 ^ s`
  have hn : n + 2 ≤ 2 ^ (s + 2) := by
    have := (Nat.le_pow_clog one_lt_two n).trans (Nat.pow_le_pow_right two_pos hs)
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    rw [pow_add]
    omega
  have hB : B ≤ 2 ^ B := Nat.lt_two_pow_self.le
  have hm : s ≤ max s 1 := le_max_left s 1
  have hm1 : 1 ≤ max s 1 := le_max_right s 1
  have hexp : s + 2 + B + E * s ≤ (3 + B + E) * max s 1 := by
    have h1 : (2 + B) * 1 ≤ (2 + B) * max s 1 := Nat.mul_le_mul_left _ hm1
    have h2 : E * s ≤ E * max s 1 := Nat.mul_le_mul_left _ hm
    linarith
  have hbound : (n + 2) * storageBound Symbol State k (k * s) ≤ 2 ^ ((3 + B + E) * max s 1) :=
    calc (n + 2) * storageBound Symbol State k (k * s)
        ≤ 2 ^ (s + 2) * (B * 2 ^ (storageBoundExp Symbol k * (k * s))) :=
          Nat.mul_le_mul hn (storageBound_le_base_mul_pow (k * s))
      _ ≤ 2 ^ (s + 2) * (2 ^ B * 2 ^ (E * s)) := by
          rw [show storageBoundExp Symbol k * (k * s) = E * s by ring]
          gcongr
      _ = 2 ^ (s + 2 + B + E * s) := by rw [pow_add, pow_add, pow_add]; ring
      _ ≤ 2 ^ ((3 + B + E) * max s 1) := Nat.pow_le_pow_right two_pos hexp
  exact_mod_cast hbound

/-! ### Steps only depend on configurations without the output tape -/

private theorem state_eq_of_core_eq {x : List Symbol} {c₁ c₂ : Cfg k Symbol State x}
    (h : c₁.core = c₂.core) : c₁.state = c₂.state :=
  congrArg (fun C => C.2.state) h

private theorem headSymbols_eq_of_core_eq {x : List Symbol} {c₁ c₂ : Cfg k Symbol State x}
    (h : c₁.core = c₂.core) : c₁.headSymbols = c₂.headSymbols := by
  rcases c₁ with ⟨q₁, i₁, w₁, p₁, o₁⟩
  rcases c₂ with ⟨q₂, i₂, w₂, p₂, o₂⟩
  simp only [Cfg.core, Cfg.storage, Prod.mk.injEq, Storage.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

private theorem core_apply_eq_of_core_eq {x : List Symbol} (a : Action k Symbol State)
    {c₁ c₂ : Cfg k Symbol State x} (h : c₁.core = c₂.core) :
    (a.apply c₁).core = (a.apply c₂).core := by
  rcases c₁ with ⟨q₁, i₁, w₁, p₁, o₁⟩
  rcases c₂ with ⟨q₂, i₂, w₂, p₂, o₂⟩
  simp only [Cfg.core, Cfg.storage, Prod.mk.injEq, Storage.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- A running step, in terms of an action of the transition relation. -/
private theorem exists_action_of_mem_runningStepRel {M : MultiTapeNTM k Symbol State}
    {x : List Symbol} {c c' : Cfg k Symbol State x} (h : (c, c') ∈ M.runningStepRel x) :
    ∃ q, c.state = some q ∧ ∃ a, M.Tr q c.inputSymbol c.workTapeSymbols a ∧ c' = a.apply c := by
  obtain ⟨hrun, hstep⟩ := h
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hrun
  refine ⟨q, hq, ?_⟩
  simpa [MultiTapeNTM.Step, hq] using hstep

/-- A configuration with a running state steps by every action of the transition relation. -/
private theorem mem_runningStepRel_apply {M : MultiTapeNTM k Symbol State} {x : List Symbol}
    {c : Cfg k Symbol State x} {q : State} (hq : c.state = some q) {a : Action k Symbol State}
    (ha : M.Tr q c.inputSymbol c.workTapeSymbols a) : (c, a.apply c) ∈ M.runningStepRel x :=
  ⟨by simp [Cfg.Halted, hq], by rw [MultiTapeNTM.Step, hq]; exact ⟨a, ha, rfl⟩⟩

/-- A running step from `c₁` gives a running step, to the same configuration without the output
tape, from every `c₂` with the same configuration without the output tape. -/
private theorem exists_mem_runningStepRel_of_core_eq {M : MultiTapeNTM k Symbol State}
    {x : List Symbol} {c₁ c₁' c₂ : Cfg k Symbol State x} (h : c₁.core = c₂.core)
    (h₁ : (c₁, c₁') ∈ M.runningStepRel x) :
    ∃ c₂', (c₂, c₂') ∈ M.runningStepRel x ∧ c₂'.core = c₁'.core := by
  obtain ⟨q, hq, a, ha, rfl⟩ := exists_action_of_mem_runningStepRel h₁
  have hs := congrArg HeadSymbols.inputSymbol (headSymbols_eq_of_core_eq h)
  have hw := congrArg HeadSymbols.workTapeSymbols (headSymbols_eq_of_core_eq h)
  simp only [Cfg.headSymbols] at hs hw
  refine ⟨a.apply c₂, mem_runningStepRel_apply ((state_eq_of_core_eq h).symm.trans hq) ?_,
    (core_apply_eq_of_core_eq a h).symm⟩
  rwa [← hs, ← hw]

/-! ### Out-degrees -/

/-- **Halted vertices have out-degree zero.** Let $M$ be a nondeterministic multi-tape Turing
machine, $S : \mathbb{N} \to \mathbb{N}$ and $x$ an input word. Every vertex $C$ of the
configuration graph $G_{M,x}$ in the halting state has out-degree $0$: there is no vertex $C'$ with
an edge from $C$ to $C'$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 gives the configuration graph of a deterministic machine out-degree one and does not
treat its halting configurations separately; this statement is derived here. -/
theorem encard_adj_eq_zero_of_halted (M : MultiTapeNTM k Symbol State) (S : ℕ → ℕ)
    (x : List Symbol) {C : Vertex k Symbol State x.length (S x.length)}
    (hC : C.1.2.state = none) : {C' | (configGraph M S x).Adj C C'}.encard = 0 := by
  refine Set.encard_eq_zero.mpr (Set.eq_empty_of_forall_notMem fun C' ⟨c, c', hc, _, h⟩ => ?_)
  exact h.1 ((congrArg (fun C => C.2.state) hc).trans hC)

/-- **Out-degree in the configuration graph of a deterministic machine.** Let $M$ be a
nondeterministic multi-tape Turing machine whose transition relation relates every state and tuple
of read symbols to exactly one action, let $S : \mathbb{N} \to \mathbb{N}$ and let $x$ be an input
word. Then every vertex $C$ of the configuration graph $G_{M,x}$ has out-degree at most $1$: there
is at most one vertex $C'$ with an edge from $C$ to $C'$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 states that the configuration graph of a deterministic machine, whose vertices are there
the configurations reachable from $C^x_{\mathrm{start}}$, has out-degree one; this bound, for all
the configurations that use at most $S(|x|)$ cells, is derived here. -/
theorem encard_adj_le_one {M : MultiTapeNTM k Symbol State} (hM : M.IsDeterministic)
    (S : ℕ → ℕ) (x : List Symbol) (C : Vertex k Symbol State x.length (S x.length)) :
    {C' | (configGraph M S x).Adj C C'}.encard ≤ 1 := by
  refine Set.encard_le_one_iff.mpr fun C₁ C₂ ⟨c, c₁, hc, hc₁, h₁⟩ ⟨d, c₂, hd, hc₂, h₂⟩ => ?_
  obtain ⟨q, hq, a₁, ha₁, rfl⟩ := exists_action_of_mem_runningStepRel h₁
  obtain ⟨c₂', h₂', hcore⟩ := exists_mem_runningStepRel_of_core_eq (hd.trans hc.symm) h₂
  obtain ⟨q', hq', a₂, ha₂, rfl⟩ := exists_action_of_mem_runningStepRel h₂'
  rw [Option.some_injective _ (hq'.symm.trans hq)] at ha₂
  rw [(hM q _ _).unique ha₂ ha₁] at hcore
  exact Subtype.ext (hc₁.symm.trans (hcore.trans hc₂))

/-- **Vertices reachable from the start configuration are reached by runs.** Let $M$ be a
nondeterministic multi-tape Turing machine, $S : \mathbb{N} \to \mathbb{N}$ and $x$ an input word,
and let $C_0$ and $C$ be vertices of the configuration graph $G_{M,x}$ such that $C_0$ is the start
configuration $C^x_{\mathrm{start}}$ and $G_{M,x}$ has a directed path from $C_0$ to $C$. Then some
computation path of $M$ on $x$ ends in a configuration whose configuration without the output tape
is $C$. -/
theorem exists_computationPath_of_reflTransGen {M : MultiTapeNTM k Symbol State} {S : ℕ → ℕ}
    {x : List Symbol} {C₀ C : Vertex k Symbol State x.length (S x.length)}
    (hC₀ : C₀.1 = startConfiguration M x)
    (hC : Relation.ReflTransGen (configGraph M S x).Adj C₀ C) :
    ∃ p : M.ComputationPath x, p.last.core = C.1 := by
  induction hC with
  | refl => exact ⟨⟨RelSeries.singleton _ (M.initCfg x), rfl⟩, hC₀.symm⟩
  | tail _ hadj ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨c, c', hc, hc', hstep⟩ := hadj
    obtain ⟨d, hd, hcore⟩ := exists_mem_runningStepRel_of_core_eq (hc.trans hp.symm) hstep
    exact ⟨⟨p.toRunPath.snoc d hd.2, by rw [RelSeries.head_snoc]; exact p.head_eq⟩,
      by rw [RelSeries.last_snoc, hcore, hc']⟩

/-- **Reachable vertices of out-degree zero are halted.** Let $M$ be a nondeterministic multi-tape
Turing machine whose transition relation relates every state and tuple of read symbols to exactly
one action, let $S : \mathbb{N} \to \mathbb{N}$ and let $x$ be an input word such that every
computation path of $M$ on $x$ visits at most $S(|x|)$ work-tape cells. Let $C_0$ and $C$ be
vertices of the configuration graph $G_{M,x}$ such that $C_0$ is the start configuration
$C^x_{\mathrm{start}}$ and $G_{M,x}$ has a directed path from $C_0$ to $C$. If $C$ has out-degree
$0$, that is, there is no vertex $C'$ with an edge from $C$ to $C'$, then $C$ is in the halting
state.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 states that the configuration graph of a deterministic machine, whose vertices are there
the configurations reachable from $C^x_{\mathrm{start}}$, has out-degree one; this statement is
derived here. -/
theorem state_eq_none_of_encard_adj_eq_zero {M : MultiTapeNTM k Symbol State}
    (hM : M.IsDeterministic) {S : ℕ → ℕ} {x : List Symbol} (hS : M.RunsInSpace x (S x.length))
    {C₀ C : Vertex k Symbol State x.length (S x.length)} (hC₀ : C₀.1 = startConfiguration M x)
    (hC : Relation.ReflTransGen (configGraph M S x).Adj C₀ C)
    (h : {C' | (configGraph M S x).Adj C C'}.encard = 0) : C.1.2.state = none := by
  obtain ⟨p, hp⟩ := exists_computationPath_of_reflTransGen hC₀ hC
  -- a running `C` would have a successor, which is a vertex since `M` runs in space `S`
  by_contra hrun
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hrun
  have hq' : p.last.state = some q := (congrArg (fun C => C.2.state) hp).trans hq
  obtain ⟨a, ha, -⟩ := hM q p.last.inputSymbol p.last.workTapeSymbols
  have hstep := mem_runningStepRel_apply hq' ha
  let p' : M.ComputationPath x :=
    ⟨p.toRunPath.snoc (a.apply p.last) hstep.2, by rw [RelSeries.head_snoc]; exact p.head_eq⟩
  have hlast : p'.last = a.apply p.last := RelSeries.last_snoc p.toRunPath _ hstep.2
  have huses : UsesAtMost (a.apply p.last).core (S x.length) :=
    hlast ▸ (usesAtMost_core_last p').mono (hS p')
  have hadj : (configGraph M S x).Adj C ⟨_, huses⟩ := ⟨p.last, _, hp, rfl, hstep⟩
  exact (Set.encard_ne_zero.mpr ⟨_, hadj⟩) h

/-- The actions of a machine with finitely many states and symbols form a finite type. -/
private theorem finite_action [Finite Symbol] [Finite State] :
    Finite (Action k Symbol State) :=
  Finite.of_injective
    (fun a : Action k Symbol State => (a.inputTape, a.workTapes, a.output, a.state))
    fun a b h => by
      cases a
      cases b
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl

/-- **The branching bound of a finite machine is finite.** For a nondeterministic multi-tape Turing
machine $M$ with finitely many states and finitely many tape symbols, the branching bound of its
transition relation is a natural number, not $\infty$.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4. The
nondeterministic machines of the source have two transition functions; this statement is derived
here. -/
theorem branchingBound_ne_top [Finite Symbol] [Finite State] (M : MultiTapeNTM k Symbol State) :
    branchingBound M ≠ ⊤ := by
  have := finite_action (k := k) (Symbol := Symbol) (State := State)
  refine ne_top_of_le_ne_top (b := (Set.univ : Set (Action k Symbol State)).encard) ?_ ?_
  · simpa using Set.finite_univ.encard_lt_top.ne
  · exact iSup₂_le fun q σ => iSup_le fun τ => Set.encard_le_encard (Set.subset_univ _)

/-- **Out-degree in the configuration graph of a nondeterministic machine.** Let $M$ be a
nondeterministic multi-tape Turing machine, $S : \mathbb{N} \to \mathbb{N}$ and $x$ an input word.
Then every vertex $C$ of the configuration graph $G_{M,x}$ has out-degree at most the branching
bound of the transition relation of $M$: the number of vertices $C'$ with an edge from $C$ to $C'$
is at most this branching bound.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, web draft of
2007-01-08, <https://theory.cs.princeton.edu/complexity/>: Definition 4.1 and Remark 4.2
(space-bounded computation), Section 4.1 (configuration graphs, Figure 4.2) and Claim 4.4.
Section 4.1 bounds the out-degree by two for the nondeterministic machines of the source, which have
two transition functions; the bound by the branching bound is derived here. -/
theorem encard_adj_le_branchingBound (M : MultiTapeNTM k Symbol State) (S : ℕ → ℕ)
    (x : List Symbol) (C : Vertex k Symbol State x.length (S x.length)) :
    {C' | (configGraph M S x).Adj C C'}.encard ≤ branchingBound M := by
  classical
  rcases hC : C.1.2.state with _ | q
  · rw [encard_adj_eq_zero_of_halted M S x hC]
    exact zero_le
  -- a configuration of `M` on `x` with core `C`
  let c : Cfg k Symbol State x := ⟨C.1.2.state, C.1.1, C.1.2.workTapes, C.1.2.workTapePos, []⟩
  have hc : c.core = C.1 := rfl
  have hcq : c.state = some q := hC
  -- each successor of `C` is the image of an action of the transition relation
  let f : Action k Symbol State → Vertex k Symbol State x.length (S x.length) := fun a =>
    if h : UsesAtMost (a.apply c).core (S x.length) then ⟨_, h⟩ else C
  have hsub : {C' | (configGraph M S x).Adj C C'} ⊆
      f '' {a | M.Tr q c.inputSymbol c.workTapeSymbols a} := by
    rintro C' ⟨d, d', hd, hd', h⟩
    obtain ⟨e, he, hcore⟩ := exists_mem_runningStepRel_of_core_eq (hd.trans hc.symm) h
    obtain ⟨q', hq', a, ha, rfl⟩ := exists_action_of_mem_runningStepRel he
    obtain rfl : q' = q := Option.some_injective _ (hq'.symm.trans hcq)
    have huses : UsesAtMost (a.apply c).core (S x.length) := hcore ▸ hd' ▸ C'.2
    exact ⟨a, ha, by simp only [f, huses, dite_true]; exact Subtype.ext (hcore.trans hd')⟩
  calc {C' | (configGraph M S x).Adj C C'}.encard
      ≤ (f '' {a | M.Tr q c.inputSymbol c.workTapeSymbols a}).encard := Set.encard_le_encard hsub
    _ ≤ {a | M.Tr q c.inputSymbol c.workTapeSymbols a}.encard := Set.encard_image_le _ _
    _ ≤ branchingBound M := le_iSup₂_of_le q c.inputSymbol (le_iSup_of_le c.workTapeSymbols le_rfl)

end Cslib.Complexity.ConfigurationGraph
