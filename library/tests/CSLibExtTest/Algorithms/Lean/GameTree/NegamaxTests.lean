/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.GameTree.Negamax
public meta import CSLibExt.Algorithms.Lean.GameTree.Negamax
public import Mathlib.Order.Fin.Basic
public meta import Mathlib.Order.Fin.Basic

/-!
# Negamax tests

Executed fixtures over scores from `-100` to `100`, a shifted `Fin 201` with its own negation.
`Fin 201` itself won't do, since its negation is modular and doesn't reverse the order, and making
the wrapper here also checks that `DeMorganOrder` is a class a caller can actually instantiate.

For every window with `a < b` drawn from a grid, each fixture checks Fishburn's relation for both
negated searches, the correspondence with the two-player searches for both players, and equal leaf
counts. The correspondence is checked on crossed windows too, where the leaf counts of fail-hard
and fail-soft search part company. Closed checks instantiate the theorems, the extended reals
included.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.AlphaBeta

open Cslib.Algorithms.Lean

/-- Scores from `-100` to `100`, stored shifted by `100` so that `⊥ = -100` and `⊤ = 100`. -/
private def Score := Fin 201

private instance instLinearOrderScore : LinearOrder Score := inferInstanceAs (LinearOrder (Fin 201))
private instance instBoundedOrderScore : BoundedOrder Score :=
  inferInstanceAs (BoundedOrder (Fin 201))
private instance instBEqScore : BEq Score := inferInstanceAs (BEq (Fin 201))
private instance instDecidableEqScore : DecidableEq Score := inferInstanceAs (DecidableEq (Fin 201))

private instance instNegScore : Neg Score where
  neg x := ⟨200 - x.1, by have := x.2; omega⟩

private instance instDeMorganOrderScore : DeMorganOrder Score where
  neg_neg x := by
    apply Fin.ext
    show 200 - (200 - x.1) = x.1
    have := x.2; omega
  neg_min x y := by
    have hanti : ∀ {u v : Score}, u ≤ v → -v ≤ -u := by
      intro u v h
      show 200 - v.1 ≤ 200 - u.1
      have h1 : u.1 ≤ v.1 := h
      have := u.2
      have := v.2
      omega
    rcases le_total x y with h | h
    · rw [min_eq_left h, max_eq_left (hanti h)]
    · rw [min_eq_right h, max_eq_right (hanti h)]

private def val (n : ℤ) : Score := Fin.ofNat 201 (n + 100).toNat

private def lf (n : ℤ) : GameTree Score := .leaf (val n)

private def showScore (x : Score) : ℤ := (x.1 : ℤ) - 100

/-- Check both negated searches on one window, and the correspondence with the two-player searches
for both players. The tree is read two ways: as a signed tree for the negated searches, and as an
ordinary tree whose signing the two-player searches have to match. -/
private def checkWindow (label : String) (t : GameTree Score) (a b : ℤ) : IO Bool := do
  let a' := val a
  let b' := val b
  let n := negamax t
  let h := alphaBetaNegamax a' b' t
  let s := alphaBetaNegamaxSoft a' b' t
  unless decide (Fishburn a' b' n h.ret) && decide (Fishburn a' b' n s.ret) &&
      decide (Fishburn a' b' s.ret h.ret) do
    throw (IO.userError
      s!"{label}: window [{a}, {b}]: hard {showScore h.ret}, soft {showScore s.ret}, \
        negamax {showScore n}")
  unless h.time == s.time && h.time ≤ leaves t do
    throw (IO.userError s!"{label}: window [{a}, {b}]: hard {h.time} leaves, soft {s.time}")
  -- Maximizer and minimizer, fail-hard and fail-soft, value and leaves.
  let pairs :=
    [(alphaBeta true a' b' t, alphaBetaNegamax a' b' (negateTree false t)),
      (alphaBetaSoft true a' b' t, alphaBetaNegamaxSoft a' b' (negateTree false t)),
      (alphaBeta false a' b' t, Neg.neg <$> alphaBetaNegamax (-b') (-a') (negateTree true t)),
      (alphaBetaSoft false a' b' t,
        Neg.neg <$> alphaBetaNegamaxSoft (-b') (-a') (negateTree true t))]
  for (u, v) in pairs do
    unless u.ret == v.ret && u.time == v.time do
      throw (IO.userError
        s!"{label}: window [{a}, {b}]: correspondence {showScore u.ret}/{u.time} against \
          {showScore v.ret}/{v.time}")
  return h.ret != s.ret

/-- Run the window grid on one fixture, returning how often fail-soft was sharper. -/
private def check (label : String) (t : GameTree Score) (quiet : Bool := false) : IO ℕ := do
  let n := negamax t
  unless (alphaBetaNegamax ⊥ ⊤ t).ret == n && (alphaBetaNegamaxSoft ⊥ ⊤ t).ret == n &&
      (alphaBetaNegamaxSoft n n t).ret == n do
    throw (IO.userError s!"{label}: full or single-point window isn't exact")
  unless minimax true t == negamax (negateTree false t) &&
      minimax false t == -negamax (negateTree true t) &&
      leaves (negateTree false t) == leaves t do
    throw (IO.userError s!"{label}: evaluation correspondence")
  let mut sharper := 0
  for a in [-100, -60, -25, -5, 0, 5, 25, 60, 100] do
    for b in [-100, -60, -25, -5, 0, 5, 25, 60, 100] do
      if a < b then
        if ← checkWindow label t a b then
          sharper := sharper + 1
  unless quiet do
    IO.println s!"{label}: negamax {showScore n}, fail-soft sharper on {sharper} windows, \
      {(alphaBetaNegamax ⊥ ⊤ t).time} of {leaves t} leaves with the full window"
  return sharper

-- The book's example tree, leaves `2 3 5 9 0 1 7 5`. Its leaves are all at depth three, so
-- signing it for a maximizer to move first negates every one of them, and the negated search
-- prunes exactly where the two-player search prunes.
#eval do
  let t : GameTree Score :=
    .node [.node [.node [lf 2, lf 3], .node [lf 5, lf 9]],
      .node [.node [lf 0, lf 1], .node [lf 7, lf 5]]]
  let s := negateTree false t
  unless minimax true t == val 3 && negamax s == val 3 &&
      (alphaBeta true ⊥ ⊤ t).time == 5 && (alphaBetaNegamax ⊥ ⊤ s).time == 5 &&
      (alphaBetaNegamaxSoft ⊥ ⊤ s).time == 5 do
    throw (IO.userError
      s!"book example: minimax {showScore (minimax true t)}, negamax {showScore (negamax s)}, \
        deep {(alphaBeta true ⊥ ⊤ t).time} leaves, negated {(alphaBetaNegamax ⊥ ⊤ s).time}")
  IO.println "book example: value 3 both ways, 5 of 8 leaves both ways"
  let _ ← check "book example, signed" s

-- A node without moves: fail-soft says `⊥`, fail-hard can only report the lower end. One empty
-- child is worth `⊤` to the player above it, which is where `-⊥ = ⊤` shows up in the search.
#eval do
  unless (alphaBetaNegamaxSoft (val (-10)) (val 20) (.node [])).ret == ⊥ &&
      (alphaBetaNegamax (val (-10)) (val 20) (.node [])).ret == val (-10) &&
      negamax (.node [.node []] : GameTree Score) == ⊤ &&
      (alphaBetaNegamaxSoft (val (-10)) (val 20) (.node [.node []])).ret == ⊤ do
    throw (IO.userError "empty nodes")
  IO.println "empty nodes: soft ⊥ against hard -10, and an empty child is worth ⊤"

-- Leaves at different depths, so the signing has to work depth by depth rather than by negating
-- every leaf.
#eval do
  let t : GameTree Score := .node [lf 4, .node [lf 9, .node [lf (-7), lf 2]], lf 1]
  let _ ← check "variable depth" t
  IO.println s!"variable depth: minimax {showScore (minimax true t)}, \
    negamax of the signed tree {showScore (negamax (negateTree false t))}"

-- Crossed windows: the correspondence still holds exactly, while fail-hard stops after its first
-- child and fail-soft scans on, so the leaf-count equality really does need `a < b`.
#eval do
  let t : GameTree Score := .node [lf 100, lf 100]
  let h := alphaBetaNegamax (val 10) (val 5) t
  let s := alphaBetaNegamaxSoft (val 10) (val 5) t
  let u := alphaBeta true (val 10) (val 5) t
  let v := alphaBetaNegamax (val 10) (val 5) (negateTree false t)
  unless h.time == 1 && s.time == 2 && u.ret == v.ret && u.time == v.time do
    throw (IO.userError s!"crossed window: hard {h.time}, soft {s.time}")
  IO.println "crossed window [10, 5]: correspondence exact, hard 1 leaf against soft 2"

-- Narrowing the window, over a coarse grid.
#eval do
  let t : GameTree Score :=
    .node [.node [.node [lf 3, lf (-12)], .node [lf 8, lf 2]], .node [.node [lf (-4)], lf 30]]
  for a in [-100, -25, 0, 25, 100] do
    for b in [-100, -25, 0, 25, 100] do
      for a' in [-100, -25, 0, 25, 100] do
        for b' in [-100, -25, 0, 25, 100] do
          if a < b && a' ≤ a && b ≤ b' then
            let n := alphaBetaNegamaxSoft (val a) (val b) t
            let w := alphaBetaNegamaxSoft (val a') (val b') t
            unless decide (Fishburn (val a) (val b) w.ret n.ret) && n.time ≤ w.time do
              throw (IO.userError s!"nested windows [{a}, {b}] inside [{a'}, {b'}]")
  IO.println "nested windows: narrowing loses precision at most, and costs no leaves"

#eval do
  let fixtures : List (String × GameTree Score) :=
    [("no moves", .node []),
      ("empty children", .node [.node [], lf 42, .node [.node []]]),
      ("chain of single moves", .node [.node [.node [.node [lf 42]]]]),
      ("ties everywhere", .node [.node [lf 0, lf 0], .node [lf 0, lf 0]]),
      ("ends of the order", .node [.node [lf (-100), lf 100], .node [lf 100, lf (-100)]]),
      ("deep cutoff", .node [.node [.node [lf 5, lf 6], .node [lf 7, lf 4]],
        .node [.node [lf 3]], .node [.node [lf 6], .node [lf 6, lf 9]]])]
  for (label, t) in fixtures do
    let _ ← check label t

/-- A pseudo-random tree from seed `s`, branching 0 to 3 and depth at most `d`, leaves at mixed
depths. -/
private def rand (s : ℕ) : ℕ → ℕ × GameTree Score
  | 0 => ((s * 1103515245 + 12345) % 2147483648, lf (((s % 201 : ℕ) : ℤ) - 100))
  | d + 1 =>
    let s := (s * 1103515245 + 12345) % 2147483648
    if s % 6 == 0 then (s, lf (((s / 7 % 201 : ℕ) : ℤ) - 100)) else
    let k := s / 11 % 4
    let (s, ts) := (List.range k).foldl (fun (acc : ℕ × List (GameTree Score)) _ =>
      let (s', t) := rand acc.1 d
      (s', acc.2 ++ [t])) (s, [])
    (s, .node ts)

#eval do
  let mut sharper := 0
  for i in [0:300] do
    let (_, t) := rand (i * 7919 + 1) 5
    sharper := sharper + (← check s!"random {i}" t (quiet := true))
  unless 0 < sharper do
    throw (IO.userError "fail-soft was never sharper, so the fixtures aren't exercising it")
  IO.println s!"300 pseudo-random trees: Fishburn and the correspondence on every window, \
    fail-soft sharper on {sharper} tree-window pairs"

/-! Closed checks -/

example (t : GameTree Score) :
    minimax true t = negamax (negateTree false t) ∧
      minimax false t = -negamax (negateTree true t) ∧
      negateTree true (negateTree true t) = t ∧ leaves (negateTree true t) = leaves t :=
  ⟨minimax_true_eq_negamax t, minimax_false_eq_negamax t, negateTree_negateTree true t,
    leaves_negateTree true t⟩

example (a b : Score) (t : GameTree Score) :
    alphaBeta true a b t = alphaBetaNegamax a b (negateTree false t) ∧
      alphaBeta false a b t = Neg.neg <$> alphaBetaNegamax (-b) (-a) (negateTree true t) ∧
      alphaBetaSoft true a b t = alphaBetaNegamaxSoft a b (negateTree false t) ∧
      alphaBetaSoft false a b t =
        Neg.neg <$> alphaBetaNegamaxSoft (-b) (-a) (negateTree true t) :=
  ⟨alphaBeta_true_eq_alphaBetaNegamax a b t, alphaBeta_false_eq_alphaBetaNegamax a b t,
    alphaBetaSoft_true_eq_alphaBetaNegamaxSoft a b t,
    alphaBetaSoft_false_eq_alphaBetaNegamaxSoft a b t⟩

example {a b : Score} (t : GameTree Score) (h : a < b) :
    Fishburn a b (negamax t) (alphaBetaNegamax a b t).ret ∧
      Fishburn a b (negamax t) (alphaBetaNegamaxSoft a b t).ret ∧
      Fishburn a b (alphaBetaNegamaxSoft a b t).ret (alphaBetaNegamax a b t).ret ∧
      (alphaBetaNegamaxSoft a b t).time = (alphaBetaNegamax a b t).time :=
  ⟨alphaBetaNegamax_fishburn t h, alphaBetaNegamaxSoft_fishburn t h,
    alphaBetaNegamax_fishburn_alphaBetaNegamaxSoft t h,
    alphaBetaNegamaxSoft_time_eq_alphaBetaNegamax t h⟩

example {a b a' b' : Score} (t : GameTree Score) (h : a < b) (ha : a' ≤ a) (hb : b ≤ b') :
    Fishburn a b (alphaBetaNegamaxSoft a' b' t).ret (alphaBetaNegamaxSoft a b t).ret ∧
      (alphaBetaNegamaxSoft a b t).time ≤ (alphaBetaNegamaxSoft a' b' t).time :=
  ⟨alphaBetaNegamaxSoft_fishburn_windows t h ha hb,
    alphaBetaNegamaxSoft_time_le_time_of_windows t h ha hb⟩

example {a b : Score} {t : GameTree Score} (ha : a ≤ negamax t) (hb : negamax t ≤ b) :
    (alphaBetaNegamaxSoft a b t).ret = negamax t :=
  alphaBetaNegamaxSoft_exact ha hb

example (t : GameTree Score) :
    (alphaBetaNegamax ⊥ ⊤ t).ret = negamax t ∧ (alphaBetaNegamaxSoft ⊥ ⊤ t).ret = negamax t :=
  ⟨alphaBetaNegamax_bot_top t, alphaBetaNegamaxSoft_bot_top t⟩

example (a b : Score) (t : GameTree Score) :
    (alphaBetaNegamax a b t).time ≤ leaves t ∧ (alphaBetaNegamaxSoft a b t).time ≤ leaves t :=
  ⟨alphaBetaNegamax_time_le a b t, alphaBetaNegamaxSoft_time_le a b t⟩

/-- The extended reals really do carry the whole development, infinities included. -/
example {a b : EReal} (t : GameTree EReal) (h : a < b) :
    Fishburn a b (negamax t) (alphaBetaNegamaxSoft a b t).ret ∧
      alphaBeta false a b t = Neg.neg <$> alphaBetaNegamax (-b) (-a) (negateTree true t) ∧
      (alphaBetaNegamaxSoft ⊥ ⊤ t).ret = negamax t :=
  ⟨alphaBetaNegamaxSoft_fishburn t h, alphaBeta_false_eq_alphaBetaNegamax a b t,
    alphaBetaNegamaxSoft_bot_top t⟩

example : (-(⊥ : EReal)) = ⊤ ∧ (-(⊤ : EReal)) = ⊥ :=
  ⟨DeMorganOrder.neg_bot, DeMorganOrder.neg_top⟩

#print axioms minimax_true_eq_negamax
#print axioms alphaBeta_true_eq_alphaBetaNegamax
#print axioms alphaBeta_false_eq_alphaBetaNegamax
#print axioms alphaBetaSoft_false_eq_alphaBetaNegamaxSoft
#print axioms alphaBetaNegamax_fishburn
#print axioms alphaBetaNegamaxSoft_fishburn
#print axioms alphaBetaNegamaxSoft_exact
#print axioms alphaBetaNegamaxSoft_time_eq_alphaBetaNegamax

end Cslib.Algorithms.Lean.AlphaBeta
