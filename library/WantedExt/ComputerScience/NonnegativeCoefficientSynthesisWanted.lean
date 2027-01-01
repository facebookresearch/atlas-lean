/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import CSLibExt.ComputerScience.ThresholdAutomatonSketch

@[expose] public section

namespace WantedExt.ComputerScience.NonnegativeCoefficientSynthesisWanted

open Cslib.ComputerScience.ThresholdAutomatonSketch

variable {L X P S R : Type*}

/-- **Satisfied comparison.** At parameter values $p$ and counter values $v$, a comparison with
multiplier $m$, tested counter $x$, constant entry $e_0$, indices $I$, entries $e_i$, outcome $o$
and polarity $b$ holds when comparing $\sigma(m)\,v(x)$ with
$\sigma(e_0)+\sum_{i\in I}\sigma(e_i)\,p_i$ gives $o$ exactly if $b$ is true. -/
def holdsAt (σ : S → ℤ) (p : P → ℕ) (v : X → ℕ)
    (g : GuardAtom X P S) : Prop :=
  let lhs := Sum.elim (fun n : ℕ+ => ((n : ℕ) : ℤ)) σ g.multiplier * (v g.counter : ℤ)
  let rhs := Sum.elim id σ g.offset +
    g.indices.sum (fun i => Sum.elim id σ (g.weight i) * (p i : ℤ))
  (compare lhs rhs = g.outcome) ↔ (g.agrees = true)

/-- **One rule firing.** A configuration is a multiset of process locations together with counter
values $v$. A rule moves one process from its source to its destination when every comparison of
its guard holds at $v$, adds $1$ to each counter it increments and $0$ to the others, and leaves
every other process in place. -/
def ruleStep (A : Sketch L X P S R) (σ : S → ℤ) (p : P → ℕ)
    (u v : Multiset L × (X → ℕ)) : Prop :=
  ∃ (r : R) (rest : Multiset L),
    u.1 = Multiset.cons (A.src r) rest ∧
    v.1 = Multiset.cons (A.dst r) rest ∧
    (∀ g ∈ A.tests r, holdsAt σ p u.2 g) ∧
    (∀ x : X, v.2 x = u.2 x + (if A.adds r x then 1 else 0))

/-- **Acyclic rule graph.** No location lies on a nonempty directed path back to itself,
where each edge is the source and destination of a rule, irrespective of its guard. -/
def Acyclic (A : Sketch L X P S R) : Prop :=
  ∀ l : L, ¬ Relation.TransGen
    (fun i j : L => ∃ r : R, A.src r = i ∧ A.dst r = j) l l

/-- **Assignment making a target uncoverable.** An assignment $\sigma$ must give every
counter multiplier a strictly positive value. For every allowed parameter valuation $p$,
start with all $N(p)$ processes at the initial location and every counter zero. After
any finite sequence of enabled rule firings, including the empty sequence, no process
may be at the target $c$. -/
def IsSolution (A : Sketch L X P S R) (c : L) (allowed : (P → ℕ) → Prop)
    (population : (P → ℕ) → ℕ) (σ : S → ℤ) : Prop :=
  (∀ r : R, ∀ g ∈ A.tests r, 0 < Sum.elim (fun n : ℕ+ => ((n : ℕ) : ℤ)) σ g.multiplier) ∧
    ∀ p : P → ℕ, allowed p →
      ∀ z : Multiset L × (X → ℕ),
        Relation.ReflTransGen (ruleStep A σ p)
          (Multiset.replicate (population p) A.initial, fun _ => 0) z →
        c ∉ z.1

/-- **Fresh-location sign test.** Adjoin a fresh initial location $b$ and a fresh
counter $q$. Retain all old rules, add an unguarded rule $b\to a$ to the old initial
location, and add one rule $b\to c$ guarded by $q>s$ for each indeterminate $s$.
No rule increments $q$, and no added rule increments an old counter. -/
def extendedSketch (A : Sketch L X P S R) (c : L) :
    Sketch (Option L) (Option X) P S (R ⊕ Option S) where
  initial := none
  src := fun
    | .inl r => some (A.src r)
    | .inr _ => none
  dst := fun
    | .inl r => some (A.dst r)
    | .inr none => some A.initial
    | .inr (some _) => some c
  tests := fun
    | .inl r => (A.tests r).map fun g =>
        ({ counter := some g.counter, multiplier := g.multiplier, offset := g.offset,
           indices := g.indices, weight := g.weight, outcome := g.outcome,
           agrees := g.agrees } : GuardAtom (Option X) P S)
    | .inr none => []
    | .inr (some s) =>
        [({ counter := none, multiplier := .inl 1, offset := .inr s, indices := ∅,
            weight := fun _ => .inl 0, outcome := .gt, agrees := true } : GuardAtom (Option X) P S)]
  adds := fun r x =>
    match r, x with
    | .inl i, some k => A.adds i k
    | _, _ => false

/-- **Reducing non-negative coefficient synthesis to integer coefficient synthesis.**
Let an acyclic sketch have finitely many locations, counters, rules, and coefficient
indeterminates, with target $c$ distinct from its initial location $a$, in which every
comparison is one of $<$, $\le$, $=$, $\ge$, $>$ (none excludes equality alone). Assume
some allowed valuation has positive population. The extension with fresh initial location
$b$, unincremented counter $q$, unguarded rule $b\to a$, and rules $b\to c$ guarded
by $q>s$ is acyclic. In the same environment, a non-negative assignment makes $c$
uncoverable in the original sketch if and only if an integer assignment makes $c$
uncoverable in the extension. The finiteness of the locations, counters, rules and
indeterminates restricts the input class.

Source: A. R. Balasubramanian, “Coefficient Synthesis for Threshold Automata,” ATVA
(2022), doi:10.1007/978-3-031-19135-0_9; extended version arXiv:2304.08917v3,
Section 3.3, proof of Theorem 3.1, pp. 13–14. -/
theorem_wanted nonnegative_synthesis_iff_integer_synthesis
    [_hL : Finite L] [_hX : Finite X] [_hS : Finite S] [_hR : Finite R]
    (A : Sketch L X P S R) (c : L) (hc : c ≠ A.initial) (hA : Acyclic A)
    (hrel : ∀ r : R, ∀ g ∈ A.tests r, ¬ (g.outcome = .eq ∧ g.agrees = false))
    (allowed : (P → ℕ) → Prop) (population : (P → ℕ) → ℕ)
    (hpop : ∃ p : P → ℕ, allowed p ∧ 0 < population p) :
    Acyclic (extendedSketch A c) ∧
      ((∃ σ : S → ℤ, (∀ s : S, 0 ≤ σ s) ∧ IsSolution A c allowed population σ) ↔
       ∃ τ : S → ℤ, IsSolution (extendedSketch A c) (some c) allowed population τ)

end WantedExt.ComputerScience.NonnegativeCoefficientSynthesisWanted
