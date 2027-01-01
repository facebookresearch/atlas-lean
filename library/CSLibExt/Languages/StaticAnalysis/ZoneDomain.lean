/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.DifferenceBoundMatrix
public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Ring

/-!
# The zone domain and its abstract transformers

A zone over $N$ program variables $v_1, \dots, v_N$ with values in $R$ is represented by an
$(N + 1) \times (N + 1)$ difference-bound matrix $m$ with entries in $R \cup \{+\infty\}$ whose
index $0$ is a zero variable $v_0$ pinned to $0$, so that the unary bounds $v_j \le c$ and
$-v_i \le c$ are the difference bounds $v_j - v_0 \le c$ and $v_0 - v_i \le c$. Its zone
`zoneDomain m` is the set of the assignments of $v_1, \dots, v_N$ whose extension by $v_0 = 0$
(`zoneValuation`) lies in the domain `dbmDomain m` of $m$.

The closure `zoneClosure m` runs the Floyd–Warshall pivots (`zoneFloydWarshallStep`) through every
index; it is $\bot$ when a diagonal entry of the result is negative, and otherwise the result with a
zero diagonal. Computed entry by entry (`zoneClosureTimed`), it takes $n^3 + n$ units of time for an
$n \times n$ matrix (`zoneClosureTimed_ret_time`). The four transformers are variable forgetting
(`zoneForget`), the invertible translation $v_k := v_k + c$ (`zoneTranslate`), the copy with an
offset $v_k := v_\ell + c$ (`zoneCopyOffset`, with $\ell = 0$ for $v_k := c$) and the difference
guard $v_j - v_i \le c$ (`zoneGuard`); the last two close their result. `zoneDomainBot` extends the
zone to a possibly empty result. `ZoneTransformersSoundExact R` is the proposition that the four
transformers are sound on every matrix and exact on every nonempty closed matrix over $R$.

## Main definitions

* `zoneValuation`, `zoneDomain` and `zoneDomainBot`: the extension by the zero variable and the
  zone of a matrix or of a possibly empty result.
* `zoneFloydWarshallStep` and `zoneClosure`: the Floyd–Warshall pivot and the closure.
* `zoneClosureTimed`: the closure computed entry by entry, with its cost.
* `zoneForget`, `zoneTranslate`, `zoneCopyOffset` and `zoneGuard`: the four transformers.
* `ZoneTransformersSoundExact`: soundness and exactness of the four transformers.

## Main results

* `zoneClosureTimed_ret_time`: the entry-by-entry closure returns `zoneClosure` and takes
  exactly $n^3 + n$ units of time.

## Implementation notes

* The variable $v_k$, $1 \le k \le N$, is the index `k.succ` for `k : Fin N`; the zero variable
  is the index `0`.
* The definitions work over any additive commutative group with a linear order; the statement
  for $\mathbb{Z}$, $\mathbb{Q}$ and $\mathbb{R}$ is a `theorem_wanted` in
  `WantedExt.ComputerScience.ZoneDomainTransformersWanted`.
* Main's `Cslib.StaticAnalysis.dbmClosureStep` sets every diagonal entry to $0$ at each pivot, so
  its result never shows the negative diagonal entry that signals an empty zone;
  `zoneFloydWarshallStep` keeps the diagonal, and `zoneClosure` tests it at the end. Main's
  Floyd–Warshall development `Cslib.Algorithms.Lean.FloydWarshall` takes integer weights only.

## References

* [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
  (not read; unverified)][mine2001new]
* [A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*
  (§4.4) (not read; unverified)][mine2017tutorialjournal]
-/

@[expose] public section

namespace Cslib.StaticAnalysis

variable {N n : ℕ} {R : Type*}

/-- **Extension by the zero variable.** For an assignment $s$ of the variables
$v_1, \dots, v_N$, the extension to $v_0, \dots, v_N$ takes the value $0$ at the zero variable
$v_0$ and $s_k$ at $v_k$.

Source: [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
(not read; unverified)][mine2001new]. -/
def zoneValuation [Zero R] (s : Fin N → R) : Fin (N + 1) → R :=
  Fin.cons 0 s

/-- **Zone of a difference-bound matrix.** Let $R$ be an additive commutative group with a
linear order and $m$ an $(N + 1) \times (N + 1)$ matrix with entries in $R \cup \{+\infty\}$,
indexed by the zero variable $v_0$ and the variables $v_1, \dots, v_N$. Its zone is the set of
the assignments $s$ of $v_1, \dots, v_N$ whose extension by $v_0 = 0$ satisfies every bound of
$m$, that is, lies in the domain `dbmDomain m`.

Source: [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
(not read; unverified)][mine2001new]. -/
def zoneDomain [AddCommGroup R] [LinearOrder R]
    (m : Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R)) : Set (Fin N → R) :=
  {s | zoneValuation s ∈ dbmDomain m}

/-- **Zone of a possibly empty result.** For a matrix or $\bot$, the zone of $\bot$ is the empty
set and the zone of a matrix $m$ is `zoneDomain m`.

Source: [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
(not read; unverified)][mine2001new]. -/
def zoneDomainBot [AddCommGroup R] [LinearOrder R]
    (r : WithBot (Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R))) : Set (Fin N → R) :=
  WithBot.recBotCoe ∅ zoneDomain r

/-- **Floyd–Warshall pivot.** For a pivot $k$ and an $n \times n$ matrix $m$ with entries in
$R \cup \{+\infty\}$, the pivot step has entry $\min(m_{ij}, m_{ik} + m_{kj})$ at every
$(i, j)$, the diagonal included; a summand $+\infty$ makes the sum $+\infty$.

Source: [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
(not read; unverified)][mine2001new]. -/
def zoneFloydWarshallStep [Add R] [LinearOrder R] (k : Fin n)
    (m : Matrix (Fin n) (Fin n) (WithTop R)) : Matrix (Fin n) (Fin n) (WithTop R) :=
  fun i j => min (m i j) (m i k + m k j)

/-- **Shortest-path closure of a zone.** For an $n \times n$ matrix $m$ with entries in
$R \cup \{+\infty\}$, let $d$ be the result of the Floyd–Warshall pivot steps
(`zoneFloydWarshallStep`) through $k = 0, \dots, n - 1$, in this order. The closure is $\bot$
when some diagonal entry $d_{ii}$ is negative, and otherwise the matrix with zero diagonal and
entry $d_{ij}$ at every $(i, j)$ with $i \ne j$.

Source: [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
(not read; unverified)][mine2001new]. -/
def zoneClosure [AddZeroClass R] [LinearOrder R] (m : Matrix (Fin n) (Fin n) (WithTop R)) :
    WithBot (Matrix (Fin n) (Fin n) (WithTop R)) :=
  let d := (List.finRange n).foldl (fun b k => zoneFloydWarshallStep k b) m
  if ∃ i, d i i < 0 then ⊥
  else WithBot.some (Matrix.of fun i j => if i = j then 0 else d i j)

open Cslib.Algorithms.Lean (TimeM)

/-- Row `i` of the pivot step through `k`, computed at the listed columns with one unit of time
per entry; at the other columns it keeps the entries of `b`. -/
private def pivotRowTimed [Add R] [LinearOrder R] (k i : Fin n)
    (b : Matrix (Fin n) (Fin n) (WithTop R)) : List (Fin n) → TimeM ℕ (Fin n → WithTop R)
  | [] => pure (b i)
  | j :: js => do
    let r ← pivotRowTimed k i b js
    TimeM.tick 1
    pure fun j' => if j' = j then zoneFloydWarshallStep k b i j else r j'

private theorem pivotRowTimed_ret_time [Add R] [LinearOrder R] (k i : Fin n)
    (b : Matrix (Fin n) (Fin n) (WithTop R)) (l : List (Fin n)) :
    (∀ j, (pivotRowTimed k i b l).ret j =
      if j ∈ l then zoneFloydWarshallStep k b i j else b i j) ∧
      (pivotRowTimed k i b l).time = l.length := by
  induction l with
  | nil => exact ⟨fun j => by simp [pivotRowTimed], rfl⟩
  | cons j js ih =>
    refine ⟨fun j' => ?_, ?_⟩
    · simp only [pivotRowTimed, TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, ih.1]
      by_cases h : j' = j <;> simp [h]
    · simp only [pivotRowTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih.2,
        List.length_cons]
      omega

/-- The pivot step through `k`, computed at the listed rows, row by row with one unit of time per
entry; the other rows are those of `b`. -/
private def pivotTimed [Add R] [LinearOrder R] (k : Fin n)
    (b : Matrix (Fin n) (Fin n) (WithTop R)) :
    List (Fin n) → TimeM ℕ (Matrix (Fin n) (Fin n) (WithTop R))
  | [] => pure b
  | i :: is => do
    let c ← pivotTimed k b is
    let r ← pivotRowTimed k i b (List.finRange n)
    pure (Matrix.of fun i' j => if i' = i then r j else c i' j)

private theorem pivotTimed_ret_time [Add R] [LinearOrder R] (k : Fin n)
    (b : Matrix (Fin n) (Fin n) (WithTop R)) (l : List (Fin n)) :
    (∀ i j, (pivotTimed k b l).ret i j =
      if i ∈ l then zoneFloydWarshallStep k b i j else b i j) ∧
      (pivotTimed k b l).time = l.length * n := by
  induction l with
  | nil => exact ⟨fun i j => by simp [pivotTimed], by simp [pivotTimed]⟩
  | cons i is ih =>
    refine ⟨fun i' j => ?_, ?_⟩
    · simp only [pivotTimed, TimeM.ret_bind, TimeM.ret_pure, Matrix.of_apply, List.mem_cons,
        ih.1, (pivotRowTimed_ret_time k i b (List.finRange n)).1, List.mem_finRange, ite_true]
      by_cases h : i' = i
      · subst h
        simp
      · simp [h]
    · simp only [pivotTimed, TimeM.time_bind, TimeM.time_pure, ih.2,
        (pivotRowTimed_ret_time k i b (List.finRange n)).2, List.length_finRange,
        List.length_cons]
      ring

/-- The pivot steps through the listed indices, in this order, each computed entry by entry. -/
private def zoneRoundsTimed [Add R] [LinearOrder R] :
    List (Fin n) → Matrix (Fin n) (Fin n) (WithTop R) →
      TimeM ℕ (Matrix (Fin n) (Fin n) (WithTop R))
  | [], m => pure m
  | k :: ks, m => do
    let c ← pivotTimed k m (List.finRange n)
    zoneRoundsTimed ks c

private theorem zoneRoundsTimed_ret_time [Add R] [LinearOrder R] (ks : List (Fin n))
    (m : Matrix (Fin n) (Fin n) (WithTop R)) :
    (zoneRoundsTimed ks m).ret = ks.foldl (fun b k => zoneFloydWarshallStep k b) m ∧
      (zoneRoundsTimed ks m).time = ks.length * (n * n) := by
  induction ks generalizing m with
  | nil => exact ⟨rfl, by simp [zoneRoundsTimed]⟩
  | cons k ks ih =>
    have hstep : (pivotTimed k m (List.finRange n)).ret = zoneFloydWarshallStep k m := by
      funext i j
      simp [(pivotTimed_ret_time k m (List.finRange n)).1]
    simp only [zoneRoundsTimed, TimeM.ret_bind, TimeM.time_bind, hstep, List.foldl_cons,
      List.length_cons, (pivotTimed_ret_time k m (List.finRange n)).2, List.length_finRange]
    refine ⟨(ih _).1, ?_⟩
    rw [(ih _).2]
    ring

/-- The last pass of the closure over the listed diagonal entries of `d`, one unit of time per
entry: `⊥` when one of them is negative, and otherwise `d` with a zero diagonal. -/
private def diagPassTimed [Zero R] [LinearOrder R] (d : Matrix (Fin n) (Fin n) (WithTop R)) :
    List (Fin n) → TimeM ℕ (WithBot (Matrix (Fin n) (Fin n) (WithTop R)))
  | [] => pure (WithBot.some (Matrix.of fun i j => if i = j then 0 else d i j))
  | i :: is => do
    let r ← diagPassTimed d is
    TimeM.tick 1
    pure (if d i i < 0 then ⊥ else r)

private theorem diagPassTimed_ret_time [Zero R] [LinearOrder R]
    (d : Matrix (Fin n) (Fin n) (WithTop R)) (l : List (Fin n)) :
    (diagPassTimed d l).ret = (if ∃ i ∈ l, d i i < 0 then ⊥
      else WithBot.some (Matrix.of fun i j => if i = j then 0 else d i j)) ∧
      (diagPassTimed d l).time = l.length := by
  induction l with
  | nil => simp [diagPassTimed]
  | cons i is ih =>
    refine ⟨?_, ?_⟩
    · simp only [diagPassTimed, TimeM.ret_bind, TimeM.ret_pure, ih.1]
      by_cases h : d i i < 0 <;> simp [h]
    · simp only [diagPassTimed, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih.2,
        List.length_cons]
      omega

/-- **Shortest-path closure of a zone, with its cost.** For an $n \times n$ matrix $m$ with entries
in $R \cup \{+\infty\}$, this computes the closure `zoneClosure m` entry by entry: in each of the
$n$ Floyd–Warshall pivot steps it computes the $n^2$ entries $\min(m_{ij}, m_{ik} + m_{kj})$, row
by row, from the matrix before that step, and then it tests the $n$ diagonal entries of the
result for negativity, returning $\bot$ if one is negative and otherwise the result with a zero
diagonal. It counts one unit of time for each entry computed and for each diagonal entry tested.

Source: introduced here. -/
@[no_expose]
def zoneClosureTimed [AddZeroClass R] [LinearOrder R] (m : Matrix (Fin n) (Fin n) (WithTop R)) :
    TimeM ℕ (WithBot (Matrix (Fin n) (Fin n) (WithTop R))) := do
  let d ← zoneRoundsTimed (List.finRange n) m
  diagPassTimed d (List.finRange n)

/-- **The zone closure takes cubic time.** For an $n \times n$ matrix $m$ with entries in
$R \cup \{+\infty\}$, the entry-by-entry computation `zoneClosureTimed` returns the closure
`zoneClosure m` and takes exactly $n^3 + n$ units of time, one for each of the $n^2$ entries of
each of the $n$ pivot steps and one for each of the $n$ diagonal entries tested, so that the
closure takes time $O(n^3)$.

Source: [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
(not read; unverified)][mine2001new]; the exact count $n^3 + n$ is derived here. -/
theorem zoneClosureTimed_ret_time [AddZeroClass R] [LinearOrder R]
    (m : Matrix (Fin n) (Fin n) (WithTop R)) :
    (zoneClosureTimed m).ret = zoneClosure m ∧ (zoneClosureTimed m).time = n ^ 3 + n := by
  obtain ⟨hret, htime⟩ := zoneRoundsTimed_ret_time (List.finRange n) m
  obtain ⟨hdret, hdtime⟩ :=
    diagPassTimed_ret_time (zoneRoundsTimed (List.finRange n) m).ret (List.finRange n)
  constructor
  · simp only [zoneClosureTimed, TimeM.ret_bind]
    rw [hdret, hret]
    simp only [zoneClosure, List.mem_finRange, true_and]
  · simp only [zoneClosureTimed, TimeM.time_bind, htime, hdtime, List.length_finRange]
    ring

/-- **Forgetting a variable.** For a variable $v_k$, $1 \le k \le N$, and an
$(N + 1) \times (N + 1)$ matrix $m$ with entries in $R \cup \{+\infty\}$, the transformer of
$v_k := *$ sets the entries $m_{kj}$ and $m_{ik}$ to $+\infty$ for all $i, j \ne k$ and $m_{kk}$ to
$0$, and keeps the other entries. The definition takes any matrix; it does not require $m$ to have a
nonempty zone or to be closed.

Source: a variant of the forget operator of [A. Miné, *A new numerical abstract domain based on
difference-bound matrices* (§§3–4) (not read; unverified)][mine2001new], which also replaces
each remaining entry $m_{ij}$ by $\min(m_{ij}, m_{ik} + m_{kj})$; the two agree on closed
matrices. -/
def zoneForget [Zero R] (k : Fin N) (m : Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R) :=
  fun i j => if i = k.succ ∧ j = k.succ then 0 else if i = k.succ ∨ j = k.succ then ⊤ else m i j

/-- **Invertible translation.** For a variable $v_k$, $1 \le k \le N$, a constant $c \in R$ and an
$(N + 1) \times (N + 1)$ matrix $m$ with entries in $R \cup \{+\infty\}$, the transformer of
$v_k := v_k + c$ replaces $m_{kj}$ by $m_{kj} - c$ for $j \ne k$ and $m_{ik}$ by $m_{ik} + c$ for
$i \ne k$, and keeps the other entries; $+\infty$ stays $+\infty$. The definition takes any matrix;
it does not require $m$ to have a nonempty zone or to be closed.

Source: [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
(not read; unverified)][mine2001new]. -/
def zoneTranslate [AddGroup R] (k : Fin N) (c : R)
    (m : Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R) :=
  fun i j =>
    if i = k.succ ∧ j ≠ k.succ then m i j + ↑(-c)
    else if j = k.succ ∧ i ≠ k.succ then m i j + ↑c else m i j

/-- **Copy with an offset.** For a variable $v_k$, $1 \le k \le N$, an index $\ell$ of
$v_0, \dots, v_N$, a constant $c \in R$ and an $(N + 1) \times (N + 1)$ matrix $m$ with entries in
$R \cup \{+\infty\}$, the transformer of $v_k := v_\ell + c$ (which is $v_k := c$ for $\ell = 0$)
forgets $v_k$ (`zoneForget`), sets the entry at $(\ell, k)$ to $c$ and the entry at $(k, \ell)$ to
$-c$, and returns the closure (`zoneClosure`). The transformer is meant for $\ell \ne k$, but the
definition takes any $\ell$: for $\ell = k$ both entries are the diagonal entry $(k, k)$, which gets
$c$, and the result is then $\bot$ whenever $c < 0$, since the pivot steps never increase a diagonal
entry. The definition takes any matrix; it does not require $m$ to have a nonempty zone or to be
closed.

Source: a variant of the assignment $v_k := v_\ell + c$ of [A. Miné, *A new numerical abstract
domain based on difference-bound matrices* (Definition 14.2) (not read; unverified)][mine2001new],
which does not close its result; this one returns the closure. -/
def zoneCopyOffset [AddGroup R] [LinearOrder R] (k : Fin N) (ℓ : Fin (N + 1)) (c : R)
    (m : Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R)) :
    WithBot (Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R)) :=
  zoneClosure fun i j =>
    if i = ℓ ∧ j = k.succ then ↑c else if i = k.succ ∧ j = ℓ then ↑(-c) else zoneForget k m i j

/-- **Difference guard.** For indices $i, j$ of $v_0, \dots, v_N$, a constant $c \in R$ and an
$(N + 1) \times (N + 1)$ matrix $m$ with entries in $R \cup \{+\infty\}$, the transformer of the
guard $v_j - v_i \le c$ replaces $m_{ij}$ by $\min(m_{ij}, c)$ and returns the closure
(`zoneClosure`), which is $\bot$ when a negative diagonal entry arises. The definition takes any
matrix; it does not require $m$ to have a nonempty zone or to be closed.

Source: a variant of the guard of [A. Miné, *A new numerical abstract domain based on
difference-bound matrices* (Definition 12, for two distinct indices)
(not read; unverified)][mine2001new], which does not close its result; this one returns the
closure. -/
def zoneGuard [AddZeroClass R] [LinearOrder R] (i j : Fin (N + 1)) (c : R)
    (m : Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R)) :
    WithBot (Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R)) :=
  zoneClosure fun a b => if a = i ∧ b = j then min (m a b) ↑c else m a b

/-- **Soundness and exactness of the zone transformers.** For an additive commutative group $R$
with a linear order, `ZoneTransformersSoundExact R` is the following proposition. For every $N$
and every $(N + 1) \times (N + 1)$ matrix $m$ with entries in $R \cup \{+\infty\}$, write $Z$
for the zone (`zoneDomain`, extended to $\bot$ by `zoneDomainBot`), $s[v_k \mapsto t]$ for the
assignment $s$ with the value of $v_k$ replaced by $t$, and $s_\ell$ for the value of $v_\ell$,
with $s_0 = 0$. The proposition says:
* (soundness, for every $m$) for every variable $v_k$, index $\ell \ne k$, indices $i, j$ and
  constant $c$:
  - $Z$ of the forgetting of $v_k$ contains every $s[v_k \mapsto t]$ with $s \in Z(m)$;
  - $Z$ of the translation $v_k := v_k + c$ contains every $s[v_k \mapsto s_k + c]$ with
    $s \in Z(m)$;
  - $Z$ of the copy $v_k := v_\ell + c$ contains every $s[v_k \mapsto s_\ell + c]$ with
    $s \in Z(m)$;
  - $Z$ of the guard $v_j - v_i \le c$ contains every $s \in Z(m)$ with $s_j - s_i \le c$;
* (exactness) if moreover $Z(m)$ is nonempty and $m$ is closed, that is, its closure
  (`zoneClosure`) is $m$, then
  1. the forgetting of $v_k$ is closed and its zone is $\{s[v_k \mapsto t] \mid s \in Z(m),\ t\}$;
  2. the translation is closed and its zone is $\{s[v_k \mapsto s_k + c] \mid s \in Z(m)\}$;
  3. the zone of the copy is $\{s[v_k \mapsto s_\ell + c] \mid s \in Z(m)\}$;
  4. the zone of the guard is $\{s \in Z(m) \mid s_j - s_i \le c\}$, and the guard is $\bot$
     exactly when this set is empty.

Source: [A. Miné, *A new numerical abstract domain based on difference-bound matrices* (§§3–4)
(not read; unverified)][mine2001new], for the zone representation and the translation, and
[A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation* (§4.4)
(not read; unverified)][mine2017tutorialjournal], for the properties of the transformers. -/
def ZoneTransformersSoundExact (R : Type*) [AddCommGroup R] [LinearOrder R] : Prop :=
  ∀ (N : ℕ) (m : Matrix (Fin (N + 1)) (Fin (N + 1)) (WithTop R)),
    ((∀ k : Fin N,
        {s' | ∃ s ∈ zoneDomain m, ∃ t : R, s' = Function.update s k t} ⊆
          zoneDomain (zoneForget k m)) ∧
      (∀ (k : Fin N) (c : R),
        (fun s => Function.update s k (s k + c)) '' zoneDomain m ⊆
          zoneDomain (zoneTranslate k c m)) ∧
      (∀ (k : Fin N) (ℓ : Fin (N + 1)) (c : R), ℓ ≠ k.succ →
        (fun s => Function.update s k (zoneValuation s ℓ + c)) '' zoneDomain m ⊆
          zoneDomainBot (zoneCopyOffset k ℓ c m)) ∧
      ∀ (i j : Fin (N + 1)) (c : R),
        {s | s ∈ zoneDomain m ∧ zoneValuation s j - zoneValuation s i ≤ c} ⊆
          zoneDomainBot (zoneGuard i j c m)) ∧
    ((zoneDomain m).Nonempty → zoneClosure m = ↑m →
      (∀ k : Fin N, zoneClosure (zoneForget k m) = ↑(zoneForget k m) ∧
        zoneDomain (zoneForget k m) =
          {s' | ∃ s ∈ zoneDomain m, ∃ t : R, s' = Function.update s k t}) ∧
      (∀ (k : Fin N) (c : R), zoneClosure (zoneTranslate k c m) = ↑(zoneTranslate k c m) ∧
        zoneDomain (zoneTranslate k c m) =
          (fun s => Function.update s k (s k + c)) '' zoneDomain m) ∧
      (∀ (k : Fin N) (ℓ : Fin (N + 1)) (c : R), ℓ ≠ k.succ →
        zoneDomainBot (zoneCopyOffset k ℓ c m) =
          (fun s => Function.update s k (zoneValuation s ℓ + c)) '' zoneDomain m) ∧
      ∀ (i j : Fin (N + 1)) (c : R),
        zoneDomainBot (zoneGuard i j c m) =
            {s | s ∈ zoneDomain m ∧ zoneValuation s j - zoneValuation s i ≤ c} ∧
          (zoneGuard i j c m = ⊥ ↔
            {s | s ∈ zoneDomain m ∧ zoneValuation s j - zoneValuation s i ≤ c} = ∅))

end Cslib.StaticAnalysis
