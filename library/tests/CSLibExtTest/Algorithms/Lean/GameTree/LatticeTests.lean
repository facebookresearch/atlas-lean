/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.Lattice
public meta import CSLibExt.Algorithms.Lean.GameTree.Lattice
public import Mathlib.Data.Finset.BooleanAlgebra
public meta import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Order.Fin.Basic
public meta import Mathlib.Order.Fin.Basic

/-!
# Lattice alpha-beta tests

The public searches are classical, so the executed fixtures here run the computable forms. The
agreement lemmas are what make that a test of the theorems rather than of a parallel
implementation: `latticeAlphaBeta_eq_computable` and its kin say the two are the same `TimeM`
value whenever the instances exist, cost included, and the closed checks at the end instantiate
those lemmas.

Values lie in `Fin 3 × Fin 3`, where a join takes the better coordinate from each side and no
single move need achieve it. Because the bounded relation asks nothing of the window, each
fixture runs *every* pair of ends — ordinary windows, single points, crossed windows, and
windows whose ends are incomparable — and checks boundedness for fail-hard and fail-soft search,
boundedness of the fail-hard result for the fail-soft one, clamped agreement, exactness when the
value lies in the window, and the leaf bounds. The clamping search is checked on the windows
its theorem covers, those with `a ≤ b`, where it has to return the clamped value inside the
window. Counters keep the fixtures honest: fail-soft search has to differ from fail-hard
somewhere, a cutoff has to save leaves, and incomparable windows have to occur.

Sets get the last word. `Finset Bool` runs the book's two counterexamples, and a stylized card
example over `Set Deal` shows what the lattice value does and doesn't mean when the sets are
possible deals — every deal is winnable by some play, no single play wins them all, and the
search still prunes.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

private abbrev V := Fin 3 × Fin 3

private meta def lf (x y : ℕ) : GameTree V := .leaf (Fin.ofNat 3 x, Fin.ofNat 3 y)

private meta def vals : List V :=
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]

/-- Run every window check on one tree. The counters returned are the windows where fail-soft
search differed from fail-hard, where a cutoff saved leaves, where the ends were incomparable,
where clamping changed the answer, and where the value lay in the window. -/
private meta def check (label : String) (p : Bool) (t : GameTree V) (quiet : Bool := false) :
    IO (ℕ × ℕ × ℕ × ℕ × ℕ) := do
  let v := latticeValue p t
  unless (latticeAlphaBetaComputable p ⊥ ⊤ t).ret == v &&
      (latticeAlphaBetaSoftComputable p ⊥ ⊤ t).ret == v &&
      (latticeAlphaBetaClampedComputable p ⊥ ⊤ t).ret == v do
    throw (IO.userError s!"{label}: the full window isn't exact, value {v}")
  let mut sharper := 0
  let mut pruned := 0
  let mut incomparable := 0
  let mut clamped := 0
  let mut exact := 0
  for a in vals do
    for b in vals do
      let h := latticeAlphaBetaComputable p a b t
      let s := latticeAlphaBetaSoftComputable p a b t
      let c := latticeAlphaBetaClampedComputable p a b t
      unless decide (LatticeBounded a b v h.ret) && decide (LatticeBounded a b v s.ret) &&
          decide (LatticeBounded a b s.ret h.ret) do
        throw (IO.userError
          s!"{label}: window [{a}, {b}]: hard {h.ret}, soft {s.ret}, value {v}")
      unless a ⊔ h.ret ⊓ b == a ⊔ v ⊓ b && a ⊔ s.ret ⊓ b == a ⊔ v ⊓ b do
        throw (IO.userError s!"{label}: window [{a}, {b}] doesn't agree after clamping")
      unless h.time ≤ leaves t && s.time ≤ leaves t && c.time ≤ leaves t do
        throw (IO.userError
          s!"{label}: window [{a}, {b}] evaluated {h.time}/{s.time}/{c.time} of {leaves t}")
      if decide (a ≤ b) then
        unless c.ret == a ⊔ v ⊓ b && decide (a ≤ c.ret) && decide (c.ret ≤ b) do
          throw (IO.userError
            s!"{label}: clamping search on [{a}, {b}] gave {c.ret}, value {v}")
      if decide (a ≤ v) && decide (v ≤ b) then
        exact := exact + 1
        unless h.ret == v && s.ret == v do
          throw (IO.userError s!"{label}: [{a}, {b}] contains the value {v} but isn't exact")
      if s.ret != h.ret then sharper := sharper + 1
      if h.time < leaves t || s.time < leaves t || c.time < leaves t then
        pruned := pruned + 1
      if !decide (a ≤ b) && !decide (b ≤ a) then incomparable := incomparable + 1
      if c.ret != h.ret then clamped := clamped + 1
  unless quiet do
    IO.println s!"{label} (player {p}): value {v}, {leaves t} leaves, fail-soft sharper on \
      {sharper} of 81 windows, a cutoff saved leaves on {pruned}, clamping changed {clamped}"
  return (sharper, pruned, incomparable, clamped, exact)

-- No single move achieves the join here. The first play is worth (2, 0), the second (0, 2), and
-- the value of the choice is (2, 2), which is the phenomenon a linear order can't express.
#eval do
  let t : GameTree V := .node [.node [lf 2 0, lf 2 2], .node [lf 0 2, lf 2 2]]
  unless latticeValue true t == (2, 2) &&
      latticeValue false (.node [lf 2 0, lf 2 2]) == (2, 0) &&
      latticeValue false (.node [lf 0 2, lf 2 2]) == (0, 2) do
    throw (IO.userError "the join should be (2, 2), attained by neither play")
  IO.println "incomparable plays: (2, 0) and (0, 2) join to (2, 2), which neither attains"

-- Fail-soft search remembers what it saw; fail-hard can only report the end of the window it
-- was moving. An empty node is the sharpest case, and a child below the window is the ordinary
-- one.
#eval do
  unless (latticeAlphaBetaComputable true (1, 1) (2, 2) (.node [])).ret == (1, 1) &&
      (latticeAlphaBetaSoftComputable true (1, 1) (2, 2) ((.node []) : GameTree V)).ret == (0, 0) &&
      (latticeAlphaBetaComputable true (1, 1) (2, 2) (.node [lf 0 1])).ret == (1, 1) &&
      (latticeAlphaBetaSoftComputable true (1, 1) (2, 2) (.node [lf 0 1])).ret == (0, 1) &&
      (latticeAlphaBetaComputable false (0, 0) (1, 1) (.node [])).ret == (1, 1) &&
      (latticeAlphaBetaSoftComputable false (0, 0) (1, 1)
        ((.node []) : GameTree V)).ret == (2, 2) do
    throw (IO.userError "fail-soft search should be sharper on empty and low children")
  IO.println "fail-soft: an empty node gives ⊥ where fail-hard gives the window's lower end"

-- A cutoff in the lattice: the first leaf already covers everything the window asks about, so
-- the second subtree isn't touched. The clamping search cuts off on reaching the far end
-- exactly, and its answer stays in the window where the other two don't.
#eval do
  let t : GameTree V := .node [lf 2 1, .node [lf 0 0, lf 1 1, lf 2 2]]
  let h := latticeAlphaBetaComputable true (0, 0) (2, 0) t
  let c := latticeAlphaBetaClampedComputable true (1, 0) (2, 1) (lf 0 2)
  unless h.time == 1 && h.ret == (2, 1) && leaves t == 4 &&
      c.ret == (1, 1) && (latticeAlphaBetaComputable true (1, 0) (2, 1) (lf 0 2)).ret == (0, 2) do
    throw (IO.userError s!"cutoff: hard {h.ret} in {h.time} leaves, clamped leaf {c.ret}")
  IO.println "cutoff: 1 of 4 leaves once the window is covered; a clamped leaf lies in its window"

-- Crossed and incomparable windows still have to mean something, since the bounded relation
-- doesn't case on where the result sits.
#eval do
  let t : GameTree V := .node [.node [lf 2 0, lf 0 2], .node [lf 1 1]]
  for (a, b) in [((2, 2), (0, 0)), ((2, 0), (0, 2)), ((1, 1), (1, 1))] do
    let h := latticeAlphaBetaComputable true a b t
    let s := latticeAlphaBetaSoftComputable true a b t
    unless decide (LatticeBounded a b (latticeValue true t) h.ret) &&
        decide (LatticeBounded a b (latticeValue true t) s.ret) do
      throw (IO.userError s!"window [{a}, {b}]: hard {h.ret}, soft {s.ret}")
    IO.println s!"window [{a}, {b}]: value {latticeValue true t}, hard {h.ret} \
      ({h.time} leaves), soft {s.ret} ({s.time} leaves)"

-- The linear leaf-count equality doesn't carry over, even with `a < b`. The fail-hard search
-- folds the window into its result and reaches the cutoff after one leaf; the fail-soft
-- accumulator has only seen (0, 1) and has to look at the second leaf as well.
#eval do
  let t : GameTree V := .node [lf 0 1, lf 0 0]
  let h := latticeAlphaBetaComputable true (1, 0) (1, 1) t
  let s := latticeAlphaBetaSoftComputable true (1, 0) (1, 1) t
  unless decide (((1, 0) : V) ≤ (1, 1)) && (1, 0) != (1, 1) && h.ret == (1, 1) && h.time == 1 &&
      s.ret == (0, 1) && s.time == 2 do
    throw (IO.userError s!"leaf counts: hard {h.ret} in {h.time}, soft {s.ret} in {s.time}")
  IO.println "leaf counts differ with a < b: fail-hard cuts off after 1 leaf, fail-soft \
    evaluates both and reports the sharper (0, 1)"

#eval do
  let fixtures : List (String × GameTree V) :=
    [("incomparable plays", .node [.node [lf 2 0, lf 2 2], .node [lf 0 2, lf 2 2]]),
      ("no moves", .node []),
      ("empty children", .node [.node [], lf 1 2, .node [.node []]]),
      ("chain of single moves", .node [.node [.node [.node [lf 2 1]]]]),
      ("deep cutoff", .node [.node [.node [lf 1 2, lf 2 1], .node [lf 2 2, lf 0 1]],
        .node [.node [lf 0 0]], .node [.node [lf 2 0], .node [lf 0 2, lf 1 1]]]),
      ("ties everywhere", .node [.node [lf 1 1, lf 1 1], .node [lf 1 1, lf 1 1]]),
      ("one leaf", lf 0 2)]
  for (label, t) in fixtures do
    let _ ← check label true t
    let _ ← check label false t

/-- A pseudo-random tree from seed `s`, branching 0 to 3 and depth at most `d`. Empty inner
nodes occur, since they're where the searches differ most. -/
private meta def rand (s : ℕ) : ℕ → ℕ × GameTree V
  | 0 => ((s * 1103515245 + 12345) % 2147483648, lf (s % 3) (s / 3 % 3))
  | d + 1 =>
    let s := (s * 1103515245 + 12345) % 2147483648
    if s % 6 == 0 then (s, lf (s / 7 % 3) (s / 21 % 3)) else
    let k := s / 11 % 4
    let (s, ts) := (List.range k).foldl (fun (acc : ℕ × List (GameTree V)) _ =>
      let (s', t) := rand acc.1 d
      (s', acc.2 ++ [t])) (s, [])
    (s, .node ts)

#eval do
  let mut sharper := 0
  let mut pruned := 0
  let mut incomparable := 0
  let mut clamped := 0
  let mut exact := 0
  for i in [0:200] do
    let (_, t) := rand (i * 7919 + 1) 5
    let (a, b, c, d, e) ← check s!"random {i}" (i % 2 == 0) t (quiet := true)
    sharper := sharper + a
    pruned := pruned + b
    incomparable := incomparable + c
    clamped := clamped + d
    exact := exact + e
  unless 0 < sharper && 0 < pruned && 0 < incomparable && 0 < clamped && 0 < exact do
    throw (IO.userError
      s!"vacuous counters: sharper {sharper}, pruned {pruned}, incomparable {incomparable}, \
        clamped {clamped}, exact {exact}")
  IO.println s!"200 pseudo-random trees, every one of 81 windows each: bounded for both \
    searches and against each other, clamping exact on the windows it covers; fail-soft \
    sharper on {sharper} tree-window pairs, a cutoff saved leaves on {pruned}, \
    {incomparable} windows had incomparable ends"

-- The book's counterexamples, run over finite sets. The library states them at `Set Bool`,
-- where nothing evaluates; here the decidable order lets the same trees run.
#eval do
  let t₁ : GameTree (Finset Bool) := .node [.leaf {true}]
  let t₂ : GameTree (Finset Bool) := .node [.leaf {false}]
  unless latticeValue true t₁ == {true} &&
      (latticeAlphaBetaComputable true {false} {false, true} t₁).ret == {false, true} &&
      decide (LatticeBounded {false} {false, true} (latticeValue true t₁)
        (latticeAlphaBetaComputable true {false} {false, true} t₁).ret) &&
      latticeValue true t₂ == {false} &&
      (latticeAlphaBetaComputable true ∅ {true} t₂).ret == {false} &&
      !decide (({true} : Finset Bool) ≤ {false}) && !decide (({false} : Finset Bool) ≤ {true}) do
    throw (IO.userError "the set counterexamples don't run as the book describes")
  IO.println "set counterexamples: a result at the top of the window that doesn't bound the \
    value, and one incomparable with the top"

#eval do
  let t : GameTree (Finset Bool) := .node [.node [.leaf {false}, .leaf {false, true}],
    .node [.leaf {true}, .leaf ∅]]
  for a in ([∅, {false}, {true}, {false, true}] : List (Finset Bool)) do
    for b in ([∅, {false}, {true}, {false, true}] : List (Finset Bool)) do
      unless decide (LatticeBounded a b (latticeValue true t)
            (latticeAlphaBetaComputable true a b t).ret) &&
          decide (LatticeBounded a b (latticeValue true t)
            (latticeAlphaBetaSoftComputable true a b t).ret) &&
          (!decide (a ≤ b) ||
            (latticeAlphaBetaClampedComputable true a b t).ret == a ⊔ latticeValue true t ⊓ b) do
        throw (IO.userError "finite sets: a window failed")
  IO.println "finite sets: all 16 windows bounded, clamping exact where it applies"

/-! ## A tree of sets of deals

The example is stylized rather than derived from the rules of any card game. A hidden honor is
one of four cards, one player chooses between two plays, the other then has two responses, and
each leaf is the set of deals in which the first player still succeeds after that response.
-/

private inductive Deal where | ace | king | queen | jack
deriving DecidableEq

open Deal

private def finesse : GameTree (Set Deal) :=
  .node [.leaf {ace, king, jack}, .leaf {ace, king, queen}]

private def drop : GameTree (Set Deal) :=
  .node [.leaf {queen, jack, ace}, .leaf {queen, jack, king}]

private def cardGame : GameTree (Set Deal) := .node [finesse, drop]

private theorem latticeValue_false_finesse : latticeValue false finesse = {ace, king} := by
  ext d; cases d <;> simp [finesse, latticeValue, latticeValueList]

private theorem latticeValue_false_drop : latticeValue false drop = {queen, jack} := by
  ext d; cases d <;> simp [drop, latticeValue, latticeValueList]

example : latticeValue true cardGame = Set.univ := by
  ext d
  simp only [cardGame, latticeValue, latticeValueList, latticeValue_false_finesse,
    latticeValue_false_drop]
  cases d <;> simp

/-- The two plays win in incomparable sets of deals, so no linear order on outcomes could say
this without first throwing information away. -/
example : ¬ latticeValue false finesse ≤ latticeValue false drop ∧
    ¬ latticeValue false drop ≤ latticeValue false finesse := by
  rw [latticeValue_false_finesse, latticeValue_false_drop]
  constructor
  · intro h
    have := h (by simp : ace ∈ ({ace, king} : Set Deal)); simp at this
  · intro h
    have := h (by simp : queen ∈ ({queen, jack} : Set Deal)); simp at this

/-- Every deal is winnable, and both searches say so at the full window. -/
example : (latticeAlphaBeta true (⊥ : Set Deal) ⊤ cardGame).ret = Set.univ ∧
    (latticeAlphaBetaSoft true (⊥ : Set Deal) ⊤ cardGame).ret = Set.univ := by
  have hv : latticeValue true cardGame = Set.univ := by
    ext d
    simp only [cardGame, latticeValue, latticeValueList, latticeValue_false_finesse,
      latticeValue_false_drop]
    cases d <;> simp
  rw [latticeAlphaBeta_bot_top, latticeAlphaBetaSoft_bot_top, hv]
  exact ⟨rfl, rfl⟩

/-- The qualification the example exists for. The root is a join, and a join of sets of deals
is the set of deals in which *some* play wins. A player who must choose before seeing the hidden
card can't make that choice depend on the deal, so the lattice value is an envelope over
deal-dependent play rather than a uniform strategy. -/
example : ¬ ∃ t ∈ [finesse, drop], latticeValue false t = Set.univ := by
  rintro ⟨t, ht, h⟩
  simp at ht
  rcases ht with rfl | rfl
  · rw [latticeValue_false_finesse] at h
    have := congrArg (queen ∈ ·) h; simp at this
  · rw [latticeValue_false_drop] at h
    have := congrArg (ace ∈ ·) h; simp at this

/-- Search with a target prunes in the lattice just as it should. Once the first play has
covered the deals the window asks about, the second subtree can't matter, whatever it is, and
the cost says the search didn't look at it. -/
example (t : GameTree (Set Deal)) :
    latticeAlphaBeta true (∅ : Set Deal) {ace, king} (.node [finesse, t]) = ⟨{ace, king}, 2⟩ := by
  have hne : ({ace, king} : Set Deal) ≠ ∅ := by
    intro h
    have := congrArg (ace ∈ ·) h
    simp at this
  have hchild : latticeAlphaBeta false (∅ : Set Deal) {ace, king} finesse =
      ⟨{ace, king}, 2⟩ := by
    apply TimeM.ext <;>
      simp [finesse, latticeAlphaBeta, latticeAlphaBetaComputable,
        latticeAlphaBetaListComputable, hne]
  unfold latticeAlphaBeta at hchild
  apply TimeM.ext <;>
    simp [latticeAlphaBeta, latticeAlphaBetaComputable, latticeAlphaBetaListComputable, hchild]

/-! ## Closed checks -/

-- Nothing is asked of the underlying type for sets, and `Prop` works as well.
example {β : Type} (p : Bool) (a b : Set β) (t : GameTree (Set β)) :
    LatticeBounded a b (latticeValue p t) (latticeAlphaBeta p a b t).ret ∧
      LatticeBounded a b (latticeAlphaBetaSoft p a b t).ret (latticeAlphaBeta p a b t).ret :=
  ⟨latticeAlphaBeta_bounded_set p a b t, (latticeAlphaBetaSoft_bounded_set p a b t).2⟩

example {β : Type} (p : Bool) {a b : Set β} (t : GameTree (Set β)) (h : a ≤ b) :
    (latticeAlphaBetaClamped p a b t).ret = a ⊔ latticeValue p t ⊓ b :=
  latticeAlphaBetaClamped_set p t h

example (p : Bool) (a b : Prop) (t : GameTree Prop) :
    LatticeBounded a b (latticeValue p t) (latticeAlphaBetaSoft p a b t).ret :=
  latticeAlphaBetaSoft_bounded p a b t

-- The definitions and their cost bounds don't ask for distributivity or bounds. The integers
-- have neither end, and the fail-hard and clamping searches still run there in the classical
-- form.
example (p : Bool) (a b : ℤ) (t : GameTree ℤ) :
    (latticeAlphaBeta p a b t).time ≤ leaves t ∧
      (latticeAlphaBetaClamped p a b t).time ≤ leaves t :=
  ⟨latticeAlphaBeta_time_le p a b t, latticeAlphaBetaClamped_time_le p a b t⟩

example (a b : ℤ) (ts : List (GameTree ℤ)) :
    a ≤ (latticeAlphaBetaList true a b ts).ret ∧ (latticeAlphaBetaList false a b ts).ret ≤ b :=
  ⟨le_latticeAlphaBetaList_true a b ts, latticeAlphaBetaList_false_le a b ts⟩

-- A run of the computable search is the classical search, which is what licenses the fixtures
-- above.
example (p : Bool) (a b : V) (t : GameTree V) :
    latticeAlphaBeta p a b t = latticeAlphaBetaComputable p a b t ∧
      latticeAlphaBetaSoft p a b t = latticeAlphaBetaSoftComputable p a b t ∧
      latticeAlphaBetaClamped p a b t = latticeAlphaBetaClampedComputable p a b t :=
  ⟨latticeAlphaBeta_eq_computable p a b t, latticeAlphaBetaSoft_eq_computable p a b t,
    latticeAlphaBetaClamped_eq_computable p a b t⟩

example (p : Bool) (a b : V) (ts : List (GameTree V)) :
    LatticeBounded a b (latticeValueList p ts) (latticeAlphaBetaList p a b ts).ret ∧
      a ⊔ (latticeAlphaBetaList p a b ts).ret ⊓ b = a ⊔ latticeValueList p ts ⊓ b :=
  ⟨latticeAlphaBetaList_bounded p a b ts, latticeAlphaBetaList_clamp_eq p a b ts⟩

example (a b m : V) (ts : List (GameTree V)) :
    LatticeBounded (m ⊔ a) b (latticeValueList true ts)
        (latticeAlphaBetaSoftList true a b m ts).ret ∧
      LatticeBounded a b (latticeAlphaBetaSoftList true a b m ts).ret
        (latticeAlphaBetaList true (m ⊔ a) b ts).ret ∧
      LatticeBounded a (m ⊓ b) (latticeValueList false ts)
        (latticeAlphaBetaSoftList false a b m ts).ret ∧
      LatticeBounded a b (latticeAlphaBetaSoftList false a b m ts).ret
        (latticeAlphaBetaList false a (m ⊓ b) ts).ret :=
  ⟨latticeAlphaBetaSoftList_true_bounded a b m ts,
    latticeAlphaBetaList_true_bounded_soft a b m ts,
    latticeAlphaBetaSoftList_false_bounded a b m ts,
    latticeAlphaBetaList_false_bounded_soft a b m ts⟩

/-- Chaining the two comparisons gives fail-hard correctness again, which is a sanity check on
the direction of `latticeAlphaBeta_bounded_soft` rather than a new proof of it. -/
example (p : Bool) (a b : V) (t : GameTree V) :
    LatticeBounded a b (latticeValue p t) (latticeAlphaBeta p a b t).ret :=
  (latticeAlphaBetaSoft_bounded p a b t).trans (latticeAlphaBeta_bounded_soft p a b t)

-- Over a linear order the lattice names and the linear ones are the same search, and the
-- bounded relation is Fishburn's.
example (p : Bool) (a b : Fin 101) (t : GameTree (Fin 101)) :
    latticeAlphaBeta p a b t = alphaBeta p a b t ∧
      latticeAlphaBetaSoft p a b t = alphaBetaSoft p a b t ∧
      latticeValue p t = minimax p t :=
  ⟨latticeAlphaBeta_eq_alphaBeta p a b t, latticeAlphaBetaSoft_eq_alphaBetaSoft p a b t,
    latticeValue_eq_minimax p t⟩

example (p : Bool) {a b : Fin 101} (t : GameTree (Fin 101)) (h : a < b) :
    Fishburn a b (minimax p t) (alphaBetaSoft p a b t).ret := by
  have h₁ := latticeAlphaBetaSoft_bounded p a b t
  rw [latticeValue_eq_minimax, latticeAlphaBetaSoft_eq_alphaBetaSoft] at h₁
  exact (latticeBounded_iff_fishburn h).mp h₁

-- The two relation counterexamples below are the Archive entry's, at `Set Bool` in place of
-- `int set` (Nipkow, Alpha-Beta Pruning, `Alpha_Beta_Lattice.thy`, the `fishburn'` lemmas after
-- the remark on `eq_mod_if_bounded`).

/-- The bounded relation and Fishburn's three clauses don't imply each other as relations
either. The empty result is bounded for `{false}` in the window from `∅` to `{true}`, but the
first clause would demand `{false} ≤ ∅`. -/
example :
    LatticeBounded (∅ : Set Bool) {true} {false} ∅ ∧
      ¬ (((∅ : Set Bool) ≤ ∅ → ({false} : Set Bool) ≤ ∅) ∧
        ((∅ : Set Bool) < ∅ ∧ (∅ : Set Bool) < {true} → (∅ : Set Bool) = {false}) ∧
        (({true} : Set Bool) ≤ ∅ → (∅ : Set Bool) ≤ {false})) := by
  simp [LatticeBounded]

/-- And the clauses can hold vacuously for a value they say nothing about: `{false}` satisfies
none of the three alternatives for the window from `∅` to `{true}`, so the clauses accept it
as an approximation to `{true}`, which the bounded relation doesn't. -/
example :
    (({false} : Set Bool) ≤ ∅ → ({true} : Set Bool) ≤ {false}) ∧
      ((∅ : Set Bool) < {false} ∧ ({false} : Set Bool) < {true} →
        ({false} : Set Bool) = {true}) ∧
      (({true} : Set Bool) ≤ {false} → ({false} : Set Bool) ≤ {true}) ∧
      ¬ LatticeBounded (∅ : Set Bool) {true} {true} {false} := by
  have h₁ : ¬ ({false} : Set Bool) ≤ ∅ := by
    intro h
    have := h (by simp : false ∈ ({false} : Set Bool))
    simp at this
  have h₂ : ¬ ({false} : Set Bool) < {true} := by
    intro h
    have := h.le (by simp : false ∈ ({false} : Set Bool))
    simp at this
  have h₃ : ¬ ({true} : Set Bool) ≤ {false} := by
    intro h
    have := h (by simp : true ∈ ({true} : Set Bool))
    simp at this
  refine ⟨fun h => absurd h h₁, fun h => absurd h.2 h₂, fun h => absurd h h₃, ?_⟩
  intro h
  have := h.1 (by simp : true ∈ ({true} : Set Bool) ⊓ {true})
  simp at this

#print axioms latticeAlphaBeta_bounded
#print axioms latticeAlphaBetaSoft_bounded
#print axioms latticeAlphaBeta_bounded_soft
#print axioms latticeAlphaBetaClamped_eq
#print axioms latticeAlphaBeta_not_fishburn_cases
#print axioms latticeAlphaBeta_eq_computable
#print axioms latticeAlphaBeta_eq_alphaBeta
#print axioms latticeAlphaBetaClamped_set

end Cslib.Algorithms.Lean.AlphaBeta
