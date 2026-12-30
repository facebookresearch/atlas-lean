/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import MathlibExt.Computability.CommunicationComplexity.Disjointness
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Pătraşcu's multiphase problem

The batch update receives the whole vector. In Ko's version, each update receives only
one bit and its position. In both versions only memory passes between operations, and the
query program is chosen from the index alone. The original three time bounds are stated
separately: a probe count does not measure the time spent on local computation.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.CellProbe

open MathlibExt.Computability.CommunicationComplexity (disjFn)
open scoped NNReal

variable {n k m s w : ℕ}

/-- **Pătraşcu's multiphase problem.** Fix natural numbers $n,k,s,w$, a Boolean function $f$
of two $n$-bit strings and nonnegative real probe budgets $t_u,t_q$. In Phase I a preprocessing
map takes a tuple $x$ of $k$ such strings to a memory of $s$ cells of $w$ bits. In Phase II a
deterministic cell-probe program chosen by an $n$-bit string $y$ runs on this memory. For every
$x,y$ it must use at most $n t_u$ probes, the budget of $t_u$ per bit for the batch. In Phase III,
for each index $0 \le i < k$, the deterministic program for $i$ must return $f(x_i,y)$ on the
updated memory using at most $t_q$ probes. Every read or write counts once; preprocessing is
uncharged. The update bound applies even for $k=0$, when there is no query.

Sources: Mihai Pătraşcu, *Towards Polynomial Lower Bounds for Dynamic Problems*, STOC (2010)
(not read; unverified); Young Kun Ko, *An Omega((log n / log log n)^2) Cell-Probe Lower Bound
for Dynamic Boolean Data Structures*, FOCS (2026), arXiv:2603.25914 (not read; unverified). -/
def IsMultiphaseSolution (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (t_u t_q : ℝ≥0)
    (preprocess : (Fin k → Fin n → Bool) → Memory s w)
    (update : (Fin n → Bool) → Program s w Unit) (query : Fin k → Program s w Bool) : Prop :=
  ∀ x y,
    let u := (update y).run (preprocess x)
    (u.probes : ℝ≥0) ≤ n * t_u ∧ ∀ i,
      let q := (query i).run u.memory
      (q.probes : ℝ≥0) ≤ t_q ∧ q.result = f (x i) y

/-- **Ko's single-bit normalization of the multiphase problem.** Fix natural numbers $n,m,s,w$,
a function $f$ of two $n$-bit strings with values in $\{-1,1\}$ (the integer units), a
nonnegative real budget $t_u$ and a natural query probe count $t_{tot}(x,y,i)$ for each input.
Preprocess a tuple $x$ of $m$ such strings into $s$ cells of $w$ bits without charge. For every
$x$ and $n$-bit string $y$, run the deterministic update for position $j$ and bit $y_j$ in order
from $j=0$ to $n-1$, passing on just the memory. The largest update cost (zero for no updates)
must be at most $t_u$, even if $m=0$. For each $0 \le i < m$, the deterministic query for $i$
on the resulting memory must return $f(x_i,y)$ and use exactly $t_{tot}(x,y,i)$ probes.
Each read and write costs one probe.

Source: Young Kun Ko, *An Omega((log n / log log n)^2) Cell-Probe Lower Bound for Dynamic
Boolean Data Structures*, FOCS (2026), arXiv:2603.25914 (not read; unverified). -/
def IsKoMultiphaseSolution (f : (Fin n → Bool) → (Fin n → Bool) → ℤˣ) (t_u : ℝ≥0)
    (t_tot : (Fin m → Fin n → Bool) → (Fin n → Bool) → Fin m → ℕ)
    (preprocess : (Fin m → Fin n → Bool) → Memory s w)
    (update : Fin n → Bool → Program s w Unit) (query : Fin m → Program s w ℤˣ) : Prop :=
  ∀ x y,
    let u := (List.finRange n).foldl (fun (state : Memory s w × ℕ) j =>
      let r := (update j (y j)).run state.1
      (r.memory, max state.2 r.probes)) (preprocess x, 0)
    (u.2 : ℝ≥0) ≤ t_u ∧ ∀ i,
      let q := (query i).run u.1
      q.probes = t_tot x y i ∧ q.result = f (x i) y

/-- **Pătraşcu's single-parameter time budgets.** For a family indexed by a type $I$ with
limiting filter $L$, let $n,k$ be the natural-valued string length and string count, and let
$\tau$ and the preprocessing, update and query times $T_1,T_2,T_3$ be nonnegative real functions
on $I$. The three bounds along $L$ are $T_1=O(nk\tau)$, $T_2=O(n\tau)$ and $T_3=O(\tau)$,
with the same $\tau$ in all three.

Source: Mihai Pătraşcu, *Towards Polynomial Lower Bounds for Dynamic Problems*, STOC (2010)
(not read; unverified). -/
def HasMultiphaseTimeBounds {ι : Type*} (L : Filter ι) (n k : ι → ℕ)
    (τ T₁ T₂ T₃ : ι → ℝ≥0) : Prop :=
  (fun j => (T₁ j : ℝ)) =O[L] (fun j => (n j : ℝ) * k j * τ j) ∧
  (fun j => (T₂ j : ℝ)) =O[L] (fun j => (n j : ℝ) * τ j) ∧
  (fun j => (T₃ j : ℝ)) =O[L] (fun j => (τ j : ℝ))

-- Negation changes only the return leaves, not the probes.
private def negateLeaves (p : Program s w Bool) : Program s w Bool :=
  match p with
  | .pure b => .pure (!b)
  | .read a next => .read a fun v => negateLeaves (next v)
  | .write a v next => .write a v (negateLeaves next)
termination_by structural p

private theorem run_negateLeaves (p : Program s w Bool) (mem : Memory s w) :
    (negateLeaves p).run mem = { p.run mem with result := !(p.run mem).result } := by
  induction p generalizing mem with
  | pure => rfl
  | read a next ih => simp only [negateLeaves, Program.run, ih]
  | write a v next ih => simp only [negateLeaves, Program.run, ih]

/-- **Disjointness and intersection in the multiphase problem.** For natural $n,k,s,w$,
fix a preprocessing map from a tuple $x$ of $k$ strings of $n$ bits to $s$ cells of $w$ bits,
a deterministic batch update program for each $n$-bit string $y$ and nonnegative real budgets
$t_u,t_q$. Deterministic queries using at most $t_q$ probes to decide whether $x_i$ and $y$
have no common one bit, for every input and every $0 \le i < k$, exist if and only if queries
deciding whether they have a common one bit exist with the same preprocessing, updates and
budgets. Both sides require at most $n t_u$ update probes for all inputs, even for $k=0$.

Source: Mihai Pătraşcu, *Towards Polynomial Lower Bounds for Dynamic Problems*, STOC (2010)
(not read; unverified), for the disjointness problem. -/
theorem multiphase_disjointness_iff_intersection (t_u t_q : ℝ≥0)
    (preprocess : (Fin k → Fin n → Bool) → Memory s w)
    (update : (Fin n → Bool) → Program s w Unit) :
    (∃ query, IsMultiphaseSolution (fun x y => !(disjFn n x y)) t_u t_q preprocess update query) ↔
      ∃ query, IsMultiphaseSolution (disjFn n) t_u t_q preprocess update query := by
  constructor <;> rintro ⟨q, h⟩ <;>
    refine ⟨fun i => negateLeaves (q i), fun x y => ⟨(h x y).1, fun i => ?_⟩⟩ <;>
    obtain ⟨hc, ha⟩ := (h x y).2 i <;>
    simp [run_negateLeaves, hc, ha]

end Cslib.Algorithms.Lean.CellProbe
