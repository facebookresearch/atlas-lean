/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Two-way Parikh automata on marked finite words

The head is at a cut, not on a cell. Its current control state determines whether it reads the
symbol to the left or to the right, moving across that symbol. Signed transition vectors are
summed without any intermediate counter tests. Only at an accepting halt is the existential
Presburger constraint evaluated. Visit bounds and unambiguity concern accepting runs of the
*underlying control*, including runs that fail the constraint.

This is Filiot, Guha and Mazzocchi's two-way model, not that of `Cslib.Automata.TwoWayNA`, on
which `Cslib.Automata.TwoWayDFA` is built: there the head sits on a cell of an unmarked word, each
transition moves it one cell left or right or keeps it in place, and a run accepts when the head
leaves the word on the right in an accepting state. No translation between the two models is
proved here.

Source: Filiot, Guha and Mazzocchi, *Two-Way Parikh Automata*, FSTTCS 2019, §2, pp. 3–5 of
<https://arxiv.org/abs/1907.09362v1>.
-/

@[expose] public section

namespace Cslib.Automata.TwoWayParikh

/-- Presburger terms with the primitive doubling symbol of the source's size model. -/
inductive Term where
  | zero | one | var (index : ℕ) | add (left right : Term) | twice (t : Term)
  deriving DecidableEq

def Term.eval (v : ℕ → ℤ) : Term → ℤ
  | .zero => 0
  | .one => 1
  | .var i => v i
  | .add t u => t.eval v + u.eval v
  | .twice t => 2 * t.eval v

def Term.Scoped (n : ℕ) : Term → Prop
  | .zero | .one => True
  | .var i => i < n
  | .add t u => t.Scoped n ∧ u.Scoped n
  | .twice t => t.Scoped n

/-- Quantifier-free matrix of an existential Presburger formula; order is integer order. -/
inductive Formula where
  | le (t u : Term) | neg (f : Formula) | conj (f g : Formula) | disj (f g : Formula)
  deriving DecidableEq

def Formula.Holds (v : ℕ → ℤ) : Formula → Prop
  | .le t u => t.eval v ≤ u.eval v
  | .neg f => ¬ f.Holds v
  | .conj f g => f.Holds v ∧ g.Holds v
  | .disj f g => f.Holds v ∨ g.Holds v

def Formula.Scoped (n : ℕ) : Formula → Prop
  | .le t u => t.Scoped n ∧ u.Scoped n
  | .neg f => f.Scoped n
  | .conj f g | .disj f g => f.Scoped n ∧ g.Scoped n

/-- The symbols of a marked word: the left end marker `left`, an ordinary input letter `letter` $a$
for each natural number $a$, and the right end marker `right`. The three constructors are distinct,
so the two markers differ from each other and from every letter. -/
inductive Symbol where
  | left | letter (a : ℕ) | right
  deriving DecidableEq

def marked (w : List ℕ) : List Symbol := .left :: w.map .letter ++ [.right]

/-- One control state, given by four flags: `readsRight` (the state reads the symbol to the right of
the head's cut; when the flag is false it reads the symbol to the left), `initial`, `halting` and
`final`. A machine lists its states and refers to them by position. -/
structure State where
  readsRight : Bool
  initial : Bool
  halting : Bool
  final : Bool
  deriving DecidableEq

/-- A control edge from the state at position `source` of the machine's state list, reading
`symbol`, to the state at position `target`. Its weight vector is entry `weight` of the machine's
shared table `weights`: an index into that table, not a separately chosen update. -/
structure Edge where
  source : ℕ
  symbol : Symbol
  target : ℕ
  weight : ℕ
  deriving DecidableEq

/-- Explicit finite presentation over the alphabet of natural-number letters below `alphabet`.
The first `dimension` variables of `test` denote the final vector and the following
`witnesses` variables form an existential block. -/
structure Machine where
  alphabet : ℕ
  states : List State
  dimension : ℕ
  weights : List (List ℤ)
  edges : List Edge
  witnesses : ℕ
  test : Formula
  deriving DecidableEq

namespace Machine

/-- Legal finite presentations and the delimiter restrictions of §2. In particular the weight
assignment is a function of the control edge, and an accepting state is a halting state. -/
def Valid (m : Machine) : Prop :=
  m.states ≠ [] ∧ (∀ q ∈ m.states, (q.initial → q.readsRight) ∧ (q.final → q.halting)) ∧
    (∀ v ∈ m.weights, v.length = m.dimension) ∧ m.test.Scoped (m.dimension + m.witnesses) ∧
    (∀ e ∈ m.edges, ∃ p q, m.states[e.source]? = some p ∧ m.states[e.target]? = some q ∧
      e.weight < m.weights.length ∧ p.halting = false ∧
      (∀ a, e.symbol = .letter a → a < m.alphabet) ∧
      (p.readsRight = false → e.symbol = .left → q.readsRight = true) ∧
      (p.readsRight = true → e.symbol = .right → q.readsRight = true → q.final = true) ∧
      (q.halting = true → p.readsRight = true ∧ e.symbol = .right)) ∧
    ∀ e ∈ m.edges, ∀ f ∈ m.edges, e.source = f.source → e.symbol = f.symbol →
      e.target = f.target → e.weight = f.weight

/-- The edge $e$ belongs to the machine, has source $p$, the state at position $p$ exists, and $e$
moves the head from cut $i$ to cut $j$ across the symbol it reads in the marked word of $w$. If that
state reads right, then $j = i + 1$ and position $i$ of the marked word holds the edge's `symbol`;
otherwise $i = j + 1$ and position $j$ holds it. There is no stay move and no vector test. -/
def Crosses (m : Machine) (w : List ℕ) (p i : ℕ) (e : Edge) (j : ℕ) : Prop :=
  e ∈ m.edges ∧ e.source = p ∧ ∃ st, m.states[p]? = some st ∧
    if st.readsRight then j = i + 1 ∧ (marked w)[i]? = some e.symbol
    else i = j + 1 ∧ (marked w)[j]? = some e.symbol

/-- The list of pairs of an edge and a cut is a control path on $w$ starting in state $p$ at cut
$i$: the first edge crosses from state $p$ at cut $i$ to its cut (`Crosses`), and each later edge
starts in the target state of the previous edge at the previous cut. The empty list is a path from
every state and cut. -/
def Follows (m : Machine) (w : List ℕ) : ℕ → ℕ → List (Edge × ℕ) → Prop
  | _, _, [] => True
  | p, i, (e, j) :: more => m.Crosses w p i e j ∧ m.Follows w e.target j more

/-- A run description: the index `start` of its first state and the list `steps` of the edges taken,
each paired with the head's cut after it. The run begins at cut $0$ in state `start`. -/
structure Route where
  start : ℕ
  steps : List (Edge × ℕ)
  deriving DecidableEq

/-- All cut occurrences in the run, counting its first and last configurations. -/
def Route.cuts (r : Route) : List ℕ := 0 :: r.steps.map Prod.snd

/-- Acceptance by control alone, before the final vector test. Start at cut zero in an
initial state and finish in a final state (hence halting for a valid machine). On a nonempty
halting run the last edge reads the right marker from the left. A run with no edges remains
at cut zero: its initial state may itself be final, regardless of the word's length. -/
def ControlAccepts (m : Machine) (w : List ℕ) (r : Route) : Prop :=
  (∀ a ∈ w, a < m.alphabet) ∧ (∃ p, m.states[r.start]? = some p ∧ p.initial = true) ∧
    m.Follows w r.start 0 r.steps ∧
    (r.steps = [] ∨ r.cuts.getLast? = some (marked w).length) ∧
    ∃ q, m.states[((r.steps.map (fun t => t.1.target)).getLast?.getD r.start)]? = some q ∧
      q.final = true

/-- Coordinate $i$ of the signed sum of the weight vectors along the run: the sum, over the run's
steps, of entry $i$ of the weight vector that the step's edge selects from the table `weights`,
where an out-of-range table index or coordinate counts as $0$. All lookups are in bounds for legal
runs of valid machines. The sum over the empty path is the zero vector. -/
def value (m : Machine) (r : Route) (i : Fin m.dimension) : ℤ :=
  (r.steps.map fun t => ((m.weights[t.1.weight]?.getD [])[i.val]?).getD 0).sum

/-- The terminal existential test on a vector $v$ with $d$ coordinates, where $d$ is the
`dimension`: there are integers $z_0, \dots, z_{k-1}$, where $k$ is the number of `witnesses`, such
that the `test` formula holds when variable $i$ is read as $v_i$ for $i < d$, as $z_{i-d}$ for
$d \le i < d + k$, and as $0$ for $i \ge d + k$. The free coordinates thus precede the bound integer
variables. -/
def Passes (m : Machine) (v : Fin m.dimension → ℤ) : Prop :=
  ∃ z : Fin m.witnesses → ℤ, m.test.Holds (fun i =>
    if h : i < m.dimension then v ⟨i, h⟩ else
      if j : i - m.dimension < m.witnesses then z ⟨i - m.dimension, j⟩ else 0)

/-- Acceptance of a finite word requires the same run to pass the control and weight tests. -/
def Accepts (m : Machine) (w : List ℕ) : Prop :=
  ∃ r, m.ControlAccepts w r ∧ m.Passes (m.value r)

/-- At most `k` visits to each input cut on *every control-accepting* computation. -/
def KVisit (m : Machine) (k : ℕ) : Prop :=
  ∀ w r, m.ControlAccepts w r → ∀ i, r.cuts.count i ≤ k

/-- A single finite visit bound works for every word and every accepting control run. -/
def BoundedVisit (m : Machine) : Prop := ∃ k, m.KVisit k

/-- One-way machines have no left-reading states. -/
def OneWay (m : Machine) : Prop := ∀ q ∈ m.states, q.readsRight = true

/-- For any given state and scanned symbol the finite control has at most one target. -/
def Deterministic (m : Machine) : Prop := ∀ e ∈ m.edges, ∀ f ∈ m.edges,
  e.source = f.source → e.symbol = f.symbol → e.target = f.target

/-- Every word has at most one control-accepting run: any two routes that both satisfy
`ControlAccepts` on the same word are equal. Unambiguity thus belongs to the finite control, not
only to the runs that also pass the final test. -/
def Unambiguous (m : Machine) : Prop :=
  ∀ w r t, m.ControlAccepts w r → m.ControlAccepts w t → r = t

/-- On an all-right route the successive cuts are exactly the successive natural numbers. -/
private theorem follows_oneWay_cuts {m : Machine} (h : m.OneWay) (w : List ℕ)
    (steps : List (Edge × ℕ)) (p i : ℕ) (hr : m.Follows w p i steps) :
    steps.map Prod.snd = List.range' (i + 1) steps.length := by
  induction steps generalizing p i with
  | nil => rfl
  | cons step rest ih =>
    rcases step with ⟨e, j⟩
    obtain ⟨⟨_, _, st, hst, cross⟩, tail⟩ := hr
    have hm : st ∈ m.states := List.mem_of_getElem? hst
    simp only [h st hm, ite_true] at cross
    obtain ⟨rfl, _⟩ := cross
    simp [ih _ _ tail, List.range']

/-- One-way control visits each cut at most once, independently of the final vector constraint. -/
theorem OneWay.kVisit_one {m : Machine} (h : m.OneWay) : m.KVisit 1 := by
  intro w r hr i
  have hc : r.cuts = List.range' 0 (r.steps.length + 1) := by
    unfold Route.cuts
    rw [follows_oneWay_cuts h w r.steps r.start 0 hr.2.2.1]
    rfl
  rw [hc]
  exact List.nodup_iff_count_le_one.mp (List.nodup_range' 1 (by decide)) i

/-- Increasing a uniform visit bound does not change the underlying control paths. -/
theorem KVisit.mono {m : Machine} {j k : ℕ} (h : m.KVisit j) (hjk : j ≤ k) : m.KVisit k :=
  fun w r hr i => (h w r hr i).trans hjk

end Machine
end Cslib.Automata.TwoWayParikh
