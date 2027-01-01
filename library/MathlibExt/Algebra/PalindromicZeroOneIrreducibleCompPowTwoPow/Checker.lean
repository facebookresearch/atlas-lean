/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Notation

/-!
# The finite check for sums of support exponents

The definitions of the finite calculation behind `irreducible_comp_pow_two_pow_of_card_lt` in
`MathlibExt.Algebra.PalindromicZeroOneIrreducibleCompPowTwoPow`. For given numbers of reflected
pairs and given parities, `checkMask` runs through the collisions that a congruence modulo four
forces among the pairwise sums of the support exponents. That the check proves what it is used
for is shown in that module; the largest cases are evaluated in the modules beside this one.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

namespace MathlibExt.Algebra.PalindromicZeroOneWanted

-- A strict homogeneous system in n variables. Fourier elimination is used only to
-- certify impossibility: every real solution would survive every elimination step.
private abbrev Vec (n : ℕ) := Fin n → ℤ

private def fm : {n : ℕ} → List (Vec n) → Bool
  | 0, cs => cs.isEmpty
  | n + 1, cs =>
    if cs.any (fun v => decide (v = 0)) then false else
    let z := cs.filter (fun v => v 0 == 0)
    let p := cs.filter (fun v => 0 < v 0)
    let m := cs.filter (fun v => v 0 < 0)
    let next : List (Vec n) := z.map (fun v i => v i.succ) ++ p.flatMap (fun u =>
      m.map (fun v i => u 0 * v i.succ - v 0 * u i.succ))
    fm next.eraseDups

-- Quotient the linear forms by a collision d·x = 0. The chosen coordinate vanishes
-- from all resulting forms, and evaluations are all scaled by the same positive integer.
private def project {n : ℕ} (d : Vec n) (i : Fin n) (v : Vec n) : Vec n :=
  fun j => if d i < 0 then v i * d j - d i * v j else d i * v j - v i * d j

private def weight {α : Type} (l : List (α × ℤ)) (w : α → ℤ) : ℤ :=
  (l.map (fun p => p.2 * w p.1)).sum

private def insertRow {α : Type} [DecidableEq α] (a : α × ℤ) :
    List (α × ℤ) → List (α × ℤ)
  | [] => [a]
  | b :: bs => if a.1 = b.1 then (b.1, a.2 + b.2) :: bs else b :: insertRow a bs

private def collect {α : Type} [DecidableEq α] (l : List (α × ℤ)) := l.foldr insertRow []

private def pushRows {α β : Type} (f : α → β) (l : List (α × ℤ)) :=
  l.map (fun a => (f a.1, a.2))

private def trim {α : Type} (l : List (α × ℤ)) := l.filter (fun p => p.2 % 4 != 0)

-- Store a linear form by its coefficient list before collecting equal exponents. This avoids
-- comparing functions built up by successive projections. Rows zero modulo four can be dropped.
private def unpack {n : ℕ} (v : List ℤ) : Vec n := fun i => v[i.val]?.getD 0

private def sparse {n : ℕ} (rows : List (Vec n × ℤ)) : List (Vec n × ℤ) :=
  pushRows unpack (trim (collect (pushRows List.ofFn rows)))

private def sep {n : ℕ} (a b : Vec n) := fun i => a i - b i

private def cutIndex {n : ℕ} (d : Vec n) := (List.finRange n).find? (fun i => d i != 0)

private def pivotAt : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | (key, pivot) :: rest, path => if key = path then pivot else pivotAt rest path

private def check {n : ℕ} (guide : List (ℕ × ℕ)) :
    ℕ → ℕ → List (Vec n) → List (List (Vec n)) → List (Vec n × ℤ) → Bool
  | 0, _, _, shapes, _ => shapes.any (fun s => s.all (fun v => decide (v = 0)))
  | k + 1, path, cs, shapes, rows =>
    if shapes.any (fun s => s.all (fun v => decide (v = 0))) then true else
    if weight rows (fun _ => 1) % 4 ≠ 0 then true else
    let l := sparse rows
    match l[pivotAt guide path]? with
    | none => false
    | some a =>
      if a ∈ l ∧ a.2 % 4 ≠ 0 then
        (l.erase a).all fun b =>
          if b.2 % 4 = 0 then true else
          let d := sep a.1 b.1
          match cutIndex d with
          | none => false
          | some i =>
            let p := project d i
            let cs' := cs.map p
            !fm cs' || check guide k (64 * (path + 1) + l.idxOf b) cs'
              (shapes.map (List.map p)) (pushRows p l)
      else false

private def coord (k j : ℕ) : Vec k := fun i => if i.val + 1 = j then 1 else 0

private def gap (k j : ℕ) : Vec k := sep (coord k (j + 1)) (coord k j)

-- The table records homogeneous relations between consecutive positive gaps.
private def ratios (k : ℕ) (r : List ℕ) (unit : ℕ) : List (Vec k) :=
  (List.range k).map fun j i => gap k j i - (r[j]! : ℤ) * gap k unit i

private def shapes (k : ℕ) (c : Bool) : List (List (Vec k)) :=
  let equal := ratios k (List.replicate k 1) 0
  if c then
    if k ≤ 3 then [equal] else
    if k = 4 then [[sep (gap k 1) (gap k 3), fun i => gap k 0 i - gap k 1 i - gap k 2 i],
      [sep (gap k 0) (gap k 1), sep (gap k 1) (gap k 3)]] else
    if k = 5 then [equal, ratios k [3, 2, 1, 2, 1] 2] else
    if k = 6 then [equal, ratios k [3, 3, 1, 2, 1, 2] 2, ratios k [3, 2, 1, 2, 1, 1] 2] else []
  else if k = 6 then [ratios k [1, 1, 3, 1, 2, 3] 0] else []

-- Each label is an exponent and the parity of that exponent. Reflection about the
-- middle exponent preserves its parity because the polynomial's degree is even.
private def labels (k : ℕ) (c : Bool) (b : Fin (k + 1) → Bool) : List (Vec k × Bool) :=
  let ls := (List.finRange k).map fun i =>
    (coord k i.val, if i.val = 0 then false else b i.castSucc)
  ls ++ (if c then [(coord k k, b (Fin.last k))] else []) ++
    ls.reverse.map (fun t => (fun i => 2 * coord k k i - t.1 i, t.2))

private def normRows {k : ℕ} (s : List (Vec k × Bool)) : List (Vec k × ℤ) :=
  (s.flatMap fun a => s.map fun b => (fun i => a.1 i + b.1 i, if b.2 then -1 else 1)) ++
    s.map (fun a => (fun i => a.1 i + a.1 i, -1))

-- Pivot indices guide the finite calculation. The checker verifies every candidate
-- collision regardless of these indices; the table contains no assumed exclusions.
private def guide3C : Array (List (ℕ × ℕ)) := #[
  [], [], [], [(0, 2)], [], [(0, 2)], [], []]

private def guide4P : Array (List (ℕ × ℕ)) := #[
  [], [(0, 2)], [(0, 2)], [(0, 4)], [(0, 2)], [(0, 4)], [(0, 7)], []]

private def guide4C : Array (List (ℕ × ℕ)) := #[
  [], [], [(0, 2)], [], [(0, 2)], [], [(0, 4)], [], [(0, 2)], [], [(0, 4), (4164, 2)], [],
  [(0, 8), (65, 3)], [], [], []]

private def guide5C : Array (List (ℕ × ℕ)) := #[
  [], [], [], [(0, 2)], [], [(0, 2)], [], [(0, 4)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4)], [],
  [(0, 6)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4), (64, 1), (4160, 3), (266309, 1), (4178, 2)],
  [], [(0, 6)], [], [(0, 14), (71, 2), (74, 1)], [], [(4553, 4)], [], [(4550, 4)], [], []]

private def guide6P : Array (List (ℕ × ℕ)) := #[
  [], [(0, 2)], [(0, 2)], [(0, 4)], [(0, 2)], [(0, 4)], [(0, 4)], [(0, 6)], [(0, 2)], [(0, 4)],
  [(0, 4)], [(0, 6)], [(0, 4)], [(0, 6)], [(0, 6)], [(0, 8)], [(0, 2)], [(0, 4)], [(0, 4)],
  [(0, 6)], [(0, 4), (64, 1), (4160, 2), (266310, 1), (4186, 4)],
  [(0, 6), (64, 1), (4160, 6), (266304, 3), (17043532, 1), (4182, 4)],
  [(0, 6), (4163, 6), (4165, 4), (4172, 4)], [(0, 8)],
  [(0, 4), (64, 1), (4160, 2), (266304, 5), (266310, 6), (4186, 4), (74, 24)],
  [(0, 6), (64, 1), (266308, 12), (4182, 4), (74, 20)],
  [(0, 6), (266502, 4), (4165, 4), (4169, 4), (74, 20)], [(4685, 6)],
  [(291078, 6), (4549, 4), (4551, 4), (71, 3), (72, 3)], [(4681, 6), (299648, 3)],
  [(4678, 6), (19165249, 4)], []]

private def guide6C : Array (List (ℕ × ℕ)) := #[
  [], [], [(0, 2)], [], [(0, 2)], [], [(0, 4)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4)], [],
  [(0, 6)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4)], [], [(0, 6)], [], [(0, 4)], [], [(0, 6)],
  [], [(0, 6)], [], [(0, 8)], [], [(0, 2)], [], [(0, 4)], [], [(0, 4)], [], [(0, 6)], [],
  [(0, 4), (64, 1), (4160, 2), (266311, 4), (17043974, 3), (4194, 5)], [],
  [(0, 6), (64, 1), (4160, 7), (266304, 2), (17043520, 3), (17043521, 2), (17043538, 3),
    (266313, 3), (17044105, 2), (4188, 5)],
  [], [(0, 6), (4163, 7), (4165, 2), (4168, 4), (4176, 4)], [], [(0, 8), (4166, 4), (4180, 6)],
  [], [(0, 4), (64, 1), (4160, 2), (266304, 9), (266311, 14), (4194, 5), (75, 32)], [],
  [(0, 6), (64, 1), (266308, 3), (266309, 3), (4188, 5), (75, 26)], [],
  [(0, 6), (266500, 4), (266501, 1), (17056137, 2), (266503, 8), (4165, 2), (4168, 4),
    (4173, 4), (75, 26)],
  [], [(4678, 4), (4687, 6), (73, 1)], [],
  [(291076, 4), (291077, 1), (291079, 11), (4549, 2), (4552, 4), (4555, 4), (71, 3), (72, 3),
    (73, 3)],
  [], [(4678, 4), (4683, 6), (73, 3)], [], [(4678, 4), (4680, 6), (73, 6)], [], [], []]

private def hints (k : ℕ) (c : Bool) (b : Fin (k + 1) → Bool) : List (ℕ × ℕ) :=
  let bits := (List.ofFn b).tail
  let used := if c then bits else bits.dropLast
  let i := used.foldl (fun i bit => 2 * i + bit.toNat) 0
  let table := match k, c with
    | 3, true => guide3C
    | 4, false => guide4P
    | 4, true => guide4C
    | 5, true => guide5C
    | 6, false => guide6P
    | 6, true => guide6C
    | _, _ => #[]
  table[i]?.getD []

private def checkMask (k : ℕ) (c : Bool) (b : Fin (k + 1) → Bool) :=
  check (hints k c b) (k + 1) 0 ((List.range k).map (gap k)) (shapes k c) (normRows (labels k c b))

end MathlibExt.Algebra.PalindromicZeroOneWanted
