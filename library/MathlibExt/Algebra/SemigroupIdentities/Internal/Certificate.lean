/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.CutCriteria

/-!
# The search for case distinctions over multiplication tables

This file computes candidate lists of steps for the checker of case distinctions over multiplication
tables. Nothing is proved about the search; the kernel checks whether the checker accepts its
results.
-/

public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

-- The cells `(a, b)` with `1 ≤ a ≤ n` and `1 ≤ b ≤ n` of a table of order `n`, ordered by the
-- larger one of the two numbers.
@[expose] def cells (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun m =>
    (List.range m).flatMap (fun j => [(j + 1, m + 1), (m + 1, j + 1)]) ++ [(m + 1, m + 1)]

namespace Certificate

-- The elements `1, …, n`.
private def elements (n : ℕ) : List ℕ := (List.range n).map (· + 1)

-- For `n < 8`, the permutations of `1, …, n` and their inverses, encoded by octal digits.
private def perms (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).permutations.map fun l =>
    ((l.zipIdx.map fun p => (p.1 + 1) * 8 ^ (p.2 + 1)).sum,
      (l.zipIdx.map fun p => (p.2 + 1) * 8 ^ (p.1 + 1)).sum)

-- Three elements whose products refute the partial table `c`, or else three whose products extend
-- it, if there are any.
private def findTriple (n c : ℕ) : Option (Bool × ℕ × ℕ × ℕ) := Id.run do
  let mut extend := none
  for a in elements n do
    for b in elements n do
      let x := look c a b
      if x != 0 then
        for d in elements n do
          let y := look c b d
          if y != 0 then
            let u := look c x d
            let w := look c a y
            if u != 0 && w != 0 then
              if u != w then return some (true, a, b, d)
            else if (u != 0 || w != 0) && extend.isNone then extend := some (false, a, b, d)
  return extend

-- The test `smaller`, with an early exit.
private def isSmaller (c s s' : ℕ) (t : Bool) : List (ℕ × ℕ) → Bool
  | [] => false
  | k :: L =>
    let x := look c k.1 k.2
    let y := moved c s t k
    if x == 0 || y == 0 then false
    else
      let z := look s' 0 y
      if z < x then true else if z == x then isSmaller c s s' t L else false

-- A permutation from the list `ps` with its inverse and a digit `0` or `1`, such that `c` becomes
-- smaller when it is renumbered by the permutation and, if the digit is `1`, transposed; `none` if
-- there is no such permutation.
private def findPerm (L ps : List (ℕ × ℕ)) (c : ℕ) : Option (ℕ × ℕ × ℕ) := Id.run do
  for (s, s') in ps do
    if isSmaller c s s' false L then return some (s, s', 0)
    if isSmaller c s s' true L then return some (s, s', 1)
  return none

-- Depth-first search from the tables on the stack. At the tables for which `stop` gives a step,
-- this step is used.
private partial def search (n : ℕ) (L ps : List (ℕ × ℕ)) (stop : ℕ → Option TableStep)
    (acc : Array (ℕ × TableStep)) : List ℕ → Array (ℕ × TableStep)
  | [] => acc
  | c :: st =>
    match stop c with
    | some s => search n L ps stop (acc.push (c, s)) st
    | none =>
      match findTriple n c with
      | some (true, a, b, d) => search n L ps stop (acc.push (c, 0, a, b, d)) st
      | some (false, a, b, d) =>
        let x := look c a b
        let y := look c b d
        let u := look c x d
        let c' := if u == 0 then upd c x d (look c a y) else upd c a y u
        search n L ps stop (acc.push (c, 0, a, b, d)) (c' :: st)
      | none =>
        match findPerm L ps c with
        | some (s, s', t) => search n L ps stop (acc.push (c, 2, s, s', t)) st
        | none =>
          match L.find? fun k => look c k.1 k.2 == 0 with
          | some k => search n L ps stop (acc.push (c, 1, k.1, k.2, 0)) (push n c k.1 k.2 st)
          | none => search n L ps stop (acc.push (c, 9, 0, 0, 0)) st

/-! ### Witnesses for the criteria -/

-- The closure of the set `P` under products with the elements of `gs` on the right, and also on the
-- left if `left` holds.
private partial def closure (f : ℕ → ℕ → ℕ) (n : ℕ) (left : Bool) (gs : List ℕ) (P : ℕ) : ℕ :=
  let P' := (elements n).foldl (fun Q a => if P.testBit a then
    gs.foldl (fun Q g => Q ||| (1 <<< f a g) ||| (if left then 1 <<< f g a else 0)) Q else Q) P
  if P' == P then P else closure f n left gs P'

-- Pack the entries of `l` as six-bit fields when every entry is below `64`.
private def pack (l : List ℕ) : ℕ := l.foldr (fun x r => x + 64 * r) 0

-- The first `K ≤ 6` and `j < K` with `x ^ (K + 1) = x ^ (j + 1)` for all `x`, or `(0, 0)` if there
-- are none.
private def exponents (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ × ℕ :=
  (((List.range 6).flatMap fun K => (List.range (K + 1)).map fun j => (K + 1, j)).find? fun p =>
    powB f n p.1 p.2).getD (0, 0)

-- The first solution in a list.
private def firstSome {α β : Type} (l : List α) (g : α → Option β) : Option β :=
  l.foldl (fun r x => if r.isSome then r else g x) none

-- Witnesses for the detection of the first letter.
private def firstWitness (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  (firstSome (elements n) fun p => firstSome (elements n) fun q =>
    let P := closure f n false [p, q] (1 <<< p)
    let Q := closure f n false [p, q] (1 <<< q)
    if P &&& Q == 0 then some (pack [p, q, P, Q]) else none).getD 0

-- Witnesses for the detection of the first letter after an idempotent.
private def firstAfterWitness (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  (firstSome ((elements n).filter fun e => f e e == e) fun e => firstSome (elements n) fun p =>
    firstSome (elements n) fun q =>
      let P := closure f n false [p, q] (1 <<< f e p)
      let Q := closure f n false [p, q] (1 <<< f e q)
      if P &&& Q == 0 then some (pack [e, p, q, P, Q]) else none).getD 0

-- Witnesses for the detection of cuts.
private def cutWitness (f : ℕ → ℕ → ℕ) (n : ℕ) : Option (List ℕ) :=
  let idem := (elements n).filter fun e => f e e == e
  firstSome idem fun e => firstSome idem fun g =>
    let I := closure f n true [e, g] (1 <<< f g e)
    if I.testBit (f e g) then none else some [0, e, g, I, 0]

-- Witnesses for the detection of the letters that are cut off.
private def letterWitness (f : ℕ → ℕ → ℕ) (n : ℕ) : Option (List ℕ) :=
  let idem := (elements n).filter fun e => f e e == e
  firstSome idem fun e => firstSome idem fun g =>
    firstSome ((elements n).filter fun a => f e a == a && f a g == a) fun a =>
      let I := closure f n true [e, g, a]
        ([f e g, f g e, f g a, f a e, f a a].foldl (fun I x => I ||| (1 <<< x)) 0)
      if I.testBit a then none else some [1, e, g, a, I]

-- A step of kind `5`, if the test `endB` succeeds with the exponents `K`, `j` and one of the
-- parameters that are tried.
private def endStep (f : ℕ → ℕ → ℕ) (n K j : ℕ) : Option TableStep :=
  if endB f n K j 0 0 0 then some (5, K, j, 0)
  else firstSome (elements n) fun p => firstSome (elements n) fun q => firstSome (List.range 64)
    fun v =>
      if (v.testBit p != v.testBit q) && (elements n).all fun a =>
          v.testBit (f p a) == v.testBit a && v.testBit (f q a) == v.testBit a then
        if endB f n K j p q v then some (5, K, j, pack [p, q, v]) else none
      else none

-- A step of kind `6`, if the test `cutB` succeeds with the exponents `K`, `j` and the witnesses
-- that are found.
private def cutStep (f : ℕ → ℕ → ℕ) (n K j : ℕ) : Option TableStep :=
  if linkB f n false then
    let u := firstAfterWitness f n
    let v := firstWitness f n
    firstSome [0, 1] fun t =>
      let step (β : Bool) (w : Option (List ℕ)) : Option TableStep := w.bind fun w =>
        let w := pack (w ++ [t])
        if cutB f n β K j u v w then
          some (6, pack [K, j, if β then 1 else 0], u, v + (w <<< 24)) else none
      match step false (cutWitness f n) with
      | some s => some s
      | none => if linkB f n true then step true (letterWitness f n) else none
  else none

-- A step for the table `f`, if one is found by trying `permB`, `gatherB` and then either `endB` or
-- `cutB`.
private def criterion (f : ℕ → ℕ → ℕ) (n : ℕ) : Option TableStep :=
  if permB f n then some (3, 0, 0, 0)
  else
    let (K, j) := exponents f n
    if gatherB f n true K j then some (4, K, j, 0)
    else if gatherB f n false K j then endStep f n K j
    else cutStep f n K j

-- For `n < 8`, the transpose of the table `c` in the rows and columns `1, …, n`.
private def transpose (n c : ℕ) : ℕ :=
  (cells n).foldl (fun r k => upd r k.1 k.2 (look c k.2 k.1)) 0

-- A candidate step for a complete table: a step of kind `20` with the transposed table if none of
-- the criteria applies.
private def leaf (n c : ℕ) : TableStep :=
  match criterion (look c) n with
  | some s => s
  | none =>
    match criterion (fun x y => look c y x) n with
    | some (i, a, b, d) => (i + 10, a, b, d)
    | none => (20, transpose n c, 0, 0)

-- Candidate steps for the checker, produced by the search for the stack `st` of tables of order
-- `n`.
def steps (n : ℕ) (st : List ℕ) : List TableStep :=
  (search n (cells n) (perms n) (fun _ => none) #[] st).toList.map fun p =>
    if p.2.1 == 9 then leaf n p.1 else p.2

-- The partial tables at which the case distinction for order five is divided: the first nine cells
-- are known, and the first sixteen if at least seven of these entries are `1`.
private def isFront (c : ℕ) : Bool :=
  let l := ((cells 5).take 9).map fun k => look c k.1 k.2
  l.all (· != 0) && (l.count 1 < 7 || ((cells 5).take 16).all fun k => look c k.1 k.2 != 0)

-- Candidate steps, each with the table to which it applies, that the search produces for the table
-- of order five without known entries. The search stops with a step of kind `21` at each table that
-- has known entries in the first nine of the cells `cells 5` and, if at least seven of these
-- entries are `1`, also in the first sixteen.
def frontSearch : List (ℕ × TableStep) :=
  (search 5 (cells 5) (perms 5) (fun c => if isFront c then some (21, 0, 0, 0) else none) #[]
    [0]).toList

-- Successive chunks of the list of partial tables at which `frontSearch` stops: each of the given
-- lengths takes up to that many of the tables that are left, and tables left at the end are
-- dropped.
def batches (lengths : List ℕ) : List (List ℕ) :=
  (lengths.foldl (fun (r : List (List ℕ) × List ℕ) k => (r.2.take k :: r.1, r.2.drop k))
    ([], (frontSearch.filter fun p => p.2.1 == 21).map (·.1))).1.reverse

end Certificate

end MathlibExt.Algebra.SemigroupIdentities.Internal
