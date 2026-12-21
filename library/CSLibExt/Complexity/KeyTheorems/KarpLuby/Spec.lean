/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Karp-Luby estimator for DNF counting
-/
module

public import CSLibExt.Complexity.KeyTheorems.KarpLubyDefs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.Set.Card

/-!
# The Karp-Luby estimator for DNF counting

A stratified form of the estimator of Karp and Luby, as a function of a formula, a precision and a
string of random bits. A DNF formula $\varphi = C_0 \vee \dots \vee C_{M-1}$ over the variables
$0, \dots, m - 1$ is a list of terms, each a list of literals $(v, b)$ (see `dnfSat`). For each term
$C_i$ the estimator makes $T = 2^t$ draws, each from a fresh block of $m$ random bits: the draw is
the assignment given by the block, with the variables of $C_i$ overridden by the values $C_i$
forces. When $C_i$ is consistent and the block is uniform among the bit strings of length $m$, the
draw is uniform among the assignments satisfying $C_i$. A draw is a *hit* when $C_i$ is consistent
and no earlier term $C_{i'}$, $i' < i$, is satisfied by the drawn assignment, so that $C_i$ is the
first term it satisfies; an inconsistent term never has a hit and contributes $0$. With $H_i$ hits
for $C_i$ and $k_i$ distinct variables in $C_i$, the estimate is $\sum_i 2^{m - k_i} H_i / T$,
rounded to the nearest integer (halves up).

Every satisfying assignment is counted once, at the first term it satisfies, so for uniform random
bits the unrounded estimate is an unbiased estimator of the number $N$ of satisfying assignments;
its variance is at most $M N^2 / (4 T)$. The number of draws $T$ is a power of two at least
$4 M n^2$ for the precision $n$.

## References

* [R. M. Karp and M. Luby, *Monte-Carlo algorithms for enumeration and reliability problems*
  (FOCS 1983)][karp1983montecarlo]
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.KarpLuby

/-- **Consistent term.** A term (a list of literals $(v, b)$) is consistent when no variable
occurs in it with both polarities: for all literals $(v, b)$ and $(v', b')$ of the term,
$v = v'$ implies $b = b'$. -/
def termConsistent (C : List (ℕ × Bool)) : Bool :=
  C.all fun l => C.all fun l' => l.1 != l'.1 || l.2 == l'.2

/-- **Number of variables of a term.** The number of distinct variables $v$ among the literals
$(v, b)$ of a term. -/
def termVars (C : List (ℕ × Bool)) : ℕ :=
  (C.map Prod.fst).dedup.length

/-- **Assignment drawn for a term.** Given a term $C$ and a bit string $s$, the assignment that
gives a variable $v$ the polarity of the first literal of $C$ with variable $v$, if there is
one, and otherwise the bit of $s$ at position $v$ (false if $s$ is shorter than $v + 1$). -/
def forcedAssign (C : List (ℕ × Bool)) (s : List Bool) (v : ℕ) : Bool :=
  match C.find? (fun l => l.1 == v) with
  | some l => l.2
  | none => s.getD v false

/-- **Satisfaction of a term.** An assignment $a$ satisfies a term when $a(v) = b$ for every
literal $(v, b)$ of the term. -/
def termSat (a : ℕ → Bool) (C : List (ℕ × Bool)) : Bool :=
  C.all fun l => a l.1 == l.2

/-- **Hit of a draw against earlier terms.** For a list of terms $\pi$, a term $C$ and a bit
string $s$, the draw $s$ for $C$ is a hit when $C$ is consistent and no term of $\pi$ is
satisfied by the assignment drawn for $C$ from $s$. -/
def hitTerm (π : List (List (ℕ × Bool))) (C : List (ℕ × Bool)) (s : List Bool) : Bool :=
  termConsistent C && π.all fun C' => !termSat (forcedAssign C s) C'

/-- **Hit of a draw.** For a list of terms $\varphi = (C_0, \dots, C_{M-1})$, an index $i$ and a
bit string $s$, the draw $s$ for $C_i$ is a hit when $C_i$ is consistent and none of the terms
$C_{i'}$ with $i' < i$ is satisfied by the assignment drawn for $C_i$ from $s$ (where $C_i$ is
the empty term if $i \ge M$). -/
def hit (φ : List (List (ℕ × Bool))) (i : ℕ) (s : List Bool) : Bool :=
  hitTerm (φ.take i) (φ.getD i []) s

/-- **Exponent of the number of draws.** For $M$ terms and precision $n$, the estimator draws
$2^t$ assignments per term, where $t = 2 \lvert n \rvert + \lvert M \rvert + 2$ and
$\lvert k \rvert$ is the number of binary digits of $k$ (zero for $k = 0$). Then
$2^t \ge 4 M n^2$, and $2^t \le 32 M n^2$ when $M, n \ge 1$. -/
def sampleExp (M n : ℕ) : ℕ :=
  2 * n.size + M.size + 2

/-- **Block of random bits.** For a block length $m$, the $k$-th block of a bit string $r$ is
the list of its bits at positions $k m, \dots, k m + m - 1$ (shorter if $r$ is). -/
def block (m k : ℕ) (r : List Bool) : List Bool :=
  (r.drop (k * m)).take m

/-- **Number of hits of a term.** For block length $m$, exponent $t$, a list of terms $\varphi$,
random bits $r$ and an index $i$, the number of $j < 2^t$ such that block $i 2^t + j$ of $r$
is a hit for the term $C_i$. -/
def hits (m t : ℕ) (φ : List (List (ℕ × Bool))) (r : List Bool) (i : ℕ) : ℕ :=
  ((List.range (2 ^ t)).filter fun j => hit φ i (block m (i * 2 ^ t + j) r)).length

/-- **Weighted number of hits.** The sum over the terms $C_i$ of a list of terms of
$2^{m - k_i} H_i$, where $k_i$ is the number of variables of $C_i$ and $H_i$ its number of hits
among $2^t$ draws from the random bits $r$. -/
def weightedHits (m t : ℕ) (φ : List (List (ℕ × Bool))) (r : List Bool) : ℕ :=
  ∑ i ∈ Finset.range φ.length, hits m t φ r i * 2 ^ (m - termVars (φ.getD i []))

/-- **Karp-Luby estimate.** For $m$ variables, a list of $M$ terms $\varphi$, precision $n$ and
random bits $r$, with $t$ the exponent of the number of draws for $M$ and $n$ and $W$ the
weighted number of hits, the estimate is $\lfloor (W + 2^{t-1}) / 2^t \rfloor$: the nearest
integer to $W / 2^t$, halves rounded up. -/
def estimate (m : ℕ) (φ : List (List (ℕ × Bool))) (n : ℕ) (r : List Bool) : ℕ :=
  (weightedHits m (sampleExp φ.length n) φ r + 2 ^ (sampleExp φ.length n - 1)) /
    2 ^ sampleExp φ.length n

/-- **Variables below a bound.** Every literal $(v, b)$ of every term of $\varphi$ has
$v < m$. -/
def varsBelow (m : ℕ) (φ : List (List (ℕ × Bool))) : Bool :=
  φ.all fun C => C.all fun l => decide (l.1 < m)

/-- **Number of satisfying assignments.** For $m$ variables and a DNF formula $\varphi$, the
number of assignments of booleans to the variables $0, \dots, m - 1$ (extended by false) that
satisfy $\varphi$. -/
noncomputable def satCount (m : ℕ) (φ : List (List (ℕ × Bool))) : ℕ :=
  Set.ncard {a : Fin m → Bool | dnfSat (fun v => if h : v < m then a ⟨v, h⟩ else false) φ}

end MetaMathlibExt.Complexity.KeyTheorems.KarpLuby
