/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.AlgebraicDynamicProgramming
public meta import CSLibExt.Bioinformatics.AlgebraicDynamicProgramming

/-!
# Algebraic dynamic programming tests

A Nussinov-style grammar (the first base is unpaired, or paired with a later complementary base)
on `GGCC` with Watson–Crick pairing: its candidate list is exactly six trees, one per secondary
structure, and `(())` lies in the search space; base-pair maximization returns `[2]`, counting
`[6]`, enumeration the six trees and pretty-printing the six dot-bracket strings. The grammar is
consuming and its productions have distinct root symbols, so the general theorems apply: the
search space has `6` trees, `[2]` solves the base-pair maximization instance and `[3]` does not.
A maximization algebra with the antitone function `skip(a, x) = 5 - x` violates Bellman's
principle, and on `AGC` its yield parser returns `[4]` while the maximum over the candidates is
`5`. With Nussinov's redundant grammar, both parts of `split` nonempty, the parser lists exactly
two trees for the word `AA`, both in the search space and with the same dot-bracket string `..`,
so counting returns `[2]` for one structure. A grammar with a unary symbol `wrap` that consumes no
letter is not productive: for the word `A`, its one tree `wrap(skip(A, nil))` has height `3`, so
the parser misses it at depth `|A| + 1 = 2` and finds it at depth `3`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.ADP.Test

/-- RNA bases. -/
inductive Base
  | A | C | G | U
  deriving DecidableEq, Repr

open Base

/-- Watson–Crick complementarity. -/
def wc : Base → Base → Bool
  | A, U | U, A | G, C | C, G => true
  | _, _ => false

/-- Function symbols of the Nussinov-style signature. -/
inductive NSym
  | nil | skip | pair
  deriving DecidableEq, Repr

/-- The Nussinov-style signature: `nil : {ε} → Ans`, `skip : A × Ans → Ans` and
`pair : A × Ans × A × Ans → Ans`. -/
abbrev nsig : Signature Base where
  Sym := NSym
  slots
    | .nil => [.term]
    | .skip => [.term, .ans]
    | .pair => [.term, .ans, .term, .ans]

/-- The terminal parser `base`: words of length one. -/
def base (u : List Base) : Bool := u.length == 1

/-- The Nussinov-style grammar: `s → nil(empty) | skip(base, s) | pair(base, s, base, s)`, with
the two bases of `pair` complementary. -/
def ngram : TreeGrammar nsig where
  V := Unit
  start := ()
  prods _ :=
    [⟨NSym.nil, [.term List.isEmpty], fun _ => true, rfl⟩,
     ⟨NSym.skip, [.term base, .nt ()], fun _ => true, rfl⟩,
     ⟨NSym.pair, [.term base, .nt (), .term base, .nt ()],
       fun ys => match ys with
         | [[a], _, [b], _] => wc a b
         | _ => false, rfl⟩]

/-- The word `GGCC`. -/
def w₀ : List Base := [G, G, C, C]

/-- The empty structure. -/
def tnil : Tree NSym Base := .node .nil [[]] []

/-- `(())` on `GGCC`: `G0–C3` encloses `G1–C2`. -/
def tnest : Tree NSym Base :=
  .node .pair [[G], [C]] [.node .pair [[G], [C]] [tnil, tnil], tnil]

/-- `....` on `GGCC`. -/
def t1 : Tree NSym Base :=
  .node .skip [[G]] [.node .skip [[G]] [.node .skip [[C]] [.node .skip [[C]] [tnil]]]]

/-- `.().` on `GGCC`. -/
def t2 : Tree NSym Base :=
  .node .skip [[G]] [.node .pair [[G], [C]] [tnil, .node .skip [[C]] [tnil]]]

/-- `.(.)` on `GGCC`. -/
def t3 : Tree NSym Base :=
  .node .skip [[G]] [.node .pair [[G], [C]] [.node .skip [[C]] [tnil], tnil]]

/-- `(.).` on `GGCC`. -/
def t4 : Tree NSym Base :=
  .node .pair [[G], [C]] [.node .skip [[G]] [tnil], .node .skip [[C]] [tnil]]

/-- `(..)` on `GGCC`. -/
def t5 : Tree NSym Base :=
  .node .pair [[G], [C]] [.node .skip [[G]] [.node .skip [[C]] [tnil]], tnil]

-- The search space: the candidate list is exactly these six trees, one per secondary structure.
theorem candidates_w₀ : ngram.candidates 5 () w₀ = [t1, t2, t3, t4, t5, tnest] := by decide

example : tnest ∈ ngram.searchSpace w₀ :=
  ngram.derives_of_mem_candidates (show tnest ∈ ngram.candidates 5 () w₀ by
    rw [candidates_w₀]; simp)

theorem ngram_consuming : ngram.Consuming := by
  intro v p hp hnt
  rcases List.mem_cons.mp hp with rfl | hp
  · obtain ⟨w, hw⟩ := hnt
    rcases List.mem_cons.mp hw with h | h
    · cases h
    · cases h
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨base, List.mem_cons_self .., rfl⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨base, List.mem_cons_self .., rfl⟩
  cases hp

theorem ngram_disjoint : ngram.DisjointProductions :=
  ngram.disjointProductions_of_nodup fun u => by cases u; decide

/-- Base-pair maximization: `nil = 0`, `skip(a, x) = x`, `pair(a, x, b, y) = x + y + 1`. -/
def bpmax : EvalAlgebra nsig ℕ :=
  EvalAlgebra.maximize fun f _ xs =>
    match f, xs with
    | NSym.nil, _ => 0
    | NSym.skip, [x] => x
    | NSym.pair, [x, y] => x + y + 1
    | _, _ => 0

theorem bpmax_satisfiesBellman : bpmax.SatisfiesBellman := by
  apply EvalAlgebra.satisfiesBellman_maximize
  intro f ws xs ys h
  cases f with
  | nil => exact le_rfl
  | skip =>
    rcases h with _ | ⟨h1, h⟩
    · exact le_rfl
    · rcases h with _ | ⟨h2, h⟩
      · exact h1
      · exact le_rfl
  | pair =>
    rcases h with _ | ⟨h1, h⟩
    · exact le_rfl
    · rcases h with _ | ⟨h2, h⟩
      · exact le_rfl
      · rcases h with _ | ⟨h3, h⟩
        · exact Nat.add_le_add_right (Nat.add_le_add h1 h2) 1
        · exact le_rfl

-- The three algebras on `GGCC`: at most two pairs, six structures.
example : ngram.solve bpmax 5 () w₀ = [2] := by decide
example : ngram.solve (EvalAlgebra.count nsig) 5 () w₀ = [6] := by decide
example : ngram.solve (EvalAlgebra.enum nsig) 5 () w₀ = [t1, t2, t3, t4, t5, tnest] := by decide

/-- Pretty-printing: the dot-bracket string. -/
def pretty : EvalAlgebra nsig String where
  interp f _ xs :=
    match f, xs with
    | NSym.nil, _ => ""
    | NSym.skip, [x] => "." ++ x
    | NSym.pair, [x, y] => "(" ++ x ++ ")" ++ y
    | _, _ => ""
  h z := z

example : ngram.solve pretty 5 () w₀ = ["....", ".().", ".(.)", "(.).", "(..)", "(())"] := by
  decide

-- The general theorems: the search space of `GGCC` has six trees, and `[2]` solves the base-pair
-- maximization instance.
example : (ngram.searchSpace w₀).ncard = 6 := by
  have h := ngram.solve_count_of_productive (ngram.productive_of_consuming ngram_consuming)
    ngram_disjoint w₀
  have h6 : ngram.solve (EvalAlgebra.count nsig) (w₀.length + 1) ngram.start w₀ = [6] := by decide
  rw [h6] at h
  split_ifs at h
  simp_all

example : ngram.IsSolution bpmax w₀ [2] := by
  have h := ngram.isSolution_solve_of_productive (ngram.productive_of_consuming ngram_consuming)
    ngram_disjoint bpmax_satisfiesBellman w₀
  have h2 : ngram.solve bpmax (w₀.length + 1) ngram.start w₀ = [2] := by decide
  rwa [h2] at h

-- No other list solves it: whatever the order of the trees, the maximum is `2`.
example : ¬ ngram.IsSolution bpmax w₀ [3] := by
  rintro ⟨l, -, hmem, h3⟩
  have hc : ∀ t, t ∈ l ↔ t ∈ ngram.candidates 5 () w₀ := fun t =>
    (hmem t).trans ⟨fun h => (ngram.mem_candidates_iff (n := 5) (v := ()) (u := w₀) t).mpr
      ⟨h.1, h.2, ngram.height_le_of_mem_searchSpace
        (ngram.productive_of_consuming ngram_consuming) h⟩,
      fun h => ⟨((ngram.mem_candidates_iff t).mp h).1, ((ngram.mem_candidates_iff t).mp h).2.1⟩⟩
  have hsame : ∀ b, b ∈ l.map bpmax.eval ↔ b ∈ (ngram.candidates 5 () w₀).map bpmax.eval := by
    intro b
    simp only [List.mem_map, hc]
  have h2 : ((ngram.candidates 5 () w₀).map bpmax.eval).max? = some 2 := by decide
  have h2' : (l.map bpmax.eval).max? = some 2 := by
    rw [List.max?_eq_some_iff] at h2 ⊢
    exact ⟨(hsame 2).mpr h2.1, fun b hb => h2.2 b ((hsame b).mp hb)⟩
  have : bpmax.h (l.map bpmax.eval) = [2] := by
    change (l.map bpmax.eval).max?.toList = [2]
    rw [h2']
    rfl
  rw [this] at h3
  exact absurd h3 (by decide)

/-- A maximization algebra with the antitone function `skip(a, x) = 5 - x`. -/
def antimax : EvalAlgebra nsig ℕ :=
  EvalAlgebra.maximize fun f _ xs =>
    match f, xs with
    | NSym.nil, _ => 0
    | NSym.skip, [x] => 5 - x
    | NSym.pair, [x, y] => x + y + 1
    | _, _ => 0

-- Bellman's principle fails: `h[5 - x | x ← [0, 1]] = [5]`, but `h[5 - x | x ← h [0, 1]] = [4]`.
example : ¬ antimax.SatisfiesBellman := by
  intro h
  have := h.1 NSym.skip [[A]] [[0, 1]] rfl rfl
  revert this
  decide

-- And the yield parser no longer computes the optimum: on `AGC` it returns `[4]`, while the
-- maximum over the candidates is `5`, attained by `skip(A, skip(G, skip(C, nil)))`, whose value is
-- `5 - (5 - (5 - 0)) = 5`; the parser keeps only the best value `1` for `GC` (from
-- `pair(G, nil, C, nil)`, against `0` for `skip(G, skip(C, nil))`) and returns `5 - 1 = 4`.
example : ngram.solve antimax 4 () [A, G, C] = [4] := by decide
example : antimax.h ((ngram.candidates 4 () [A, G, C]).map antimax.eval) = [5] := by decide

/-- Function symbols of Nussinov's signature. -/
inductive N78
  | nil | right | pair | split
  deriving DecidableEq, Repr

/-- Nussinov's signature: `nil : {ε} → Ans`, `right : Ans × A → Ans`,
`pair : A × Ans × A → Ans` and `split : Ans × Ans → Ans`. -/
abbrev sig78 : Signature Base where
  Sym := N78
  slots
    | .nil => [.term]
    | .right => [.ans, .term]
    | .pair => [.term, .ans, .term]
    | .split => [.ans, .ans]

/-- Nussinov's grammar
`s → nil(empty) | right(s, base) | pair(base, s, base) with basepairing | split(s, s)`,
with both parts of `split` nonempty. -/
def g78 : TreeGrammar sig78 where
  V := Unit
  start := ()
  prods _ :=
    [⟨N78.nil, [.term List.isEmpty], fun _ => true, rfl⟩,
     ⟨N78.right, [.nt (), .term base], fun _ => true, rfl⟩,
     ⟨N78.pair, [.term base, .nt (), .term base],
       fun ys => match ys with
         | [[a], _, [b]] => wc a b
         | _ => false, rfl⟩,
     ⟨N78.split, [.nt (), .nt ()],
       fun ys => match ys with
         | [y, y'] => !y.isEmpty && !y'.isEmpty
         | _ => false, rfl⟩]

/-- Pretty-printing for Nussinov's signature. -/
def pretty78 : EvalAlgebra sig78 String where
  interp f _ xs :=
    match f, xs with
    | N78.nil, _ => ""
    | N78.right, [x] => x ++ "."
    | N78.pair, [x] => "(" ++ x ++ ")"
    | N78.split, [x, y] => x ++ y
    | _, _ => ""
  h z := z

/-- `Right (Right Nil 'a') 'a'`. -/
def r1 : Tree N78 Base :=
  .node .right [[A]] [.node .right [[A]] [.node .nil [[]] []]]

/-- `Split (Right Nil 'a') (Right Nil 'a')`. -/
def r2 : Tree N78 Base :=
  .node .split [] [.node .right [[A]] [.node .nil [[]] []], .node .right [[A]] [.node .nil [[]] []]]

-- Redundancy: two distinct trees of the search space of `AA` denote the same structure `..`.
example : r1 ∈ g78.searchSpace [A, A] ∧ r2 ∈ g78.searchSpace [A, A] ∧ r1 ≠ r2 ∧
    pretty78.eval r1 = ".." ∧ pretty78.eval r2 = ".." :=
  ⟨g78.derives_of_mem_candidates (show r1 ∈ g78.candidates 3 () [A, A] by decide),
    g78.derives_of_mem_candidates (show r2 ∈ g78.candidates 3 () [A, A] by decide),
    by decide, by decide, by decide⟩

-- These are the only candidates, so counting returns two for one structure.
example : g78.candidates 3 () [A, A] = [r1, r2] := by decide
example : g78.solve (EvalAlgebra.count sig78) 3 () [A, A] = [2] := by decide

/-- Function symbols with a unary symbol `wrap` that consumes no letter. -/
inductive WSym
  | wrap | nil | skip
  deriving DecidableEq, Repr

/-- The signature `wrap : Ans → Ans`, `nil : {ε} → Ans` and `skip : A × Ans → Ans`. -/
abbrev wsig : Signature Base where
  Sym := WSym
  slots
    | .wrap => [.ans]
    | .nil => [.term]
    | .skip => [.term, .ans]

/-- The grammar `top → wrap(s)`, `s → nil(ε) | skip(base, s)`, with axiom `top` (`true`). -/
def wgram : TreeGrammar wsig where
  V := Bool
  start := true
  prods
    | true => [⟨WSym.wrap, [.nt false], fun _ => true, rfl⟩]
    | false => [⟨WSym.nil, [.term List.isEmpty], fun _ => true, rfl⟩,
        ⟨WSym.skip, [.term base, .nt false], fun _ => true, rfl⟩]

/-- `wrap(skip(A, nil))`, of height `3`, with yield `A`. -/
def wtree : Tree WSym Base := .node .wrap [] [.node .skip [[A]] [.node .nil [[]] []]]

-- The grammar is not productive: `wrap` keeps the yield of its subtree.
example : ¬ wgram.Productive := by
  intro h
  have hd := (wgram.derives_of_mem_candidates (show wtree ∈ wgram.candidates 3 true [A] by
    decide)).1
  have := h true .wrap [] _ hd (.node .skip [[A]] [.node .nil [[]] []]) (by simp)
  revert this
  decide

-- The candidates at depth `n` are the derived trees of height at most `n`: `wtree` has height `3`,
-- so depth `|A| + 1 = 2` misses it and the count is `[]`, while depth `3` finds it.
example : wtree.height = 3 := by decide
example : wtree ∉ wgram.candidates 2 true [A] := by decide
example : wgram.candidates 3 true [A] = [wtree] := by decide
example : wgram.solve (EvalAlgebra.count wsig) 2 true [A] = [] := by decide
example : wgram.solve (EvalAlgebra.count wsig) 3 true [A] = [1] := by decide

end Cslib.Bioinformatics.ADP.Test
