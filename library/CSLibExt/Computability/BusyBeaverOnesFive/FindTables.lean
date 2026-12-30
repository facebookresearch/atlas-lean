/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

meta import all CSLibExt.Computability.BusyBeaverOnesFive.Packed
meta import all CSLibExt.Computability.BusyBeaverOnesFive.FindLabels

/-!
# Finding the tables that the search leaves

The same search as in `Search`, done by compiled number operations instead of the kernel. The tactic
`search_part` needs the tables before it can state the result, which the kernel then checks.
-/

-- The declarations are private; other modules of the proof use them through `import all`.
set_option linter.privateModule false

meta section

namespace Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.certify

/-- The number with `n` ones. -/
def allOnes (n : Nat) : Nat := 1 <<< n - 1

/-- At least `w` copies of the `n` digits of `x`. -/
def copiesOf (n w x : Nat) : Nat := Id.run do
  let mut x := x
  let mut k := 1
  while k < w do
    x := x ||| (x <<< (k * n))
    k := 2 * k
  return x

/-- The number of blocks of `n` digits of `x`. -/
def blocks (n x : Nat) : Nat := if x == 0 then 0 else x.log2 / n + 1

/-- The unionOfBlocks of all blocks of `n` digits of `x`. -/
def unionOfBlocks (n x : Nat) : Nat := Id.run do
  let mut x := x
  let mut w := blocks n x
  while w > 1 do
    w := (w + 1) / 2
    x := (x &&& allOnes (w * n)) ||| (x >>> (w * n))
  return x

/-- Machines side by side, each with one digit of every number: the columns of the tables in the
order of `Tab.list`, the used states, the state and the scanned symbol, and both sides of the tape,
with one block of digits for each cell. -/
structure Machines where
  n : Nat
  t : Array Nat
  u : Array Nat
  s : Array Nat
  l : Nat
  r : Nat

/-- The machines that are about to use each of the ten instructions. -/
def Machines.current (b : Machines) : Array Nat :=
  let one := allOnes b.n
  let digit (j : Nat) (x : Bool) : Nat := if x then b.s[j]! else one ^^^ b.s[j]!
  (Array.range 10).map fun e => let q := e / 2 + 1
    digit 0 (q.testBit 0) &&& digit 1 (q.testBit 1) &&& digit 2 (q.testBit 2) &&&
      digit 3 (e % 2 == 1)

/-- The entries of the columns from number `p` on that are selected. -/
def pick (sel t : Array Nat) (p : Nat) : Nat :=
  (List.range 10).foldl (fun x e => x ||| (sel[e]! &&& t[p + e]!)) 0

/-- One step, and the machines that move, move right and move left. -/
def Machines.step (b : Machines) : Machines × Nat × Nat × Nat :=
  let sel := b.current
  let next := #[pick sel b.t 20, pick sel b.t 30, pick sel b.t 40]
  let act := next[0]! ||| next[1]! ||| next[2]!
  let mR := act &&& pick sel b.t 10
  let mL := act ^^^ mR
  let w := act &&& pick sel b.t 0
  let W := max (blocks b.n b.l) (blocks b.n b.r) + 1
  let MR := copiesOf b.n W mR
  let ML := copiesOf b.n W mL
  let s := (Array.range 3).map fun j => b.s[j]! ^^^ (act &&& (b.s[j]! ^^^ next[j]!))
  ({ b with s := s.push (under b.s[3]! mR mL b.l b.r)
            l := push b.n b.l MR ML w, r := push b.n b.r ML MR w }, act, mR, mL)

/-- Take `p` steps. -/
def Machines.run (b : Machines) (p : Nat) : Machines := Id.run do
  let mut b := b
  for _ in [0:p] do b := b.step.1
  return b

/-- Take `p` steps and collect the machines that repeat the first configuration (see `loopP`). -/
def Machines.loop (b₀ : Machines) (p : Nat) : Machines × Nat := Id.run do
  let n := b₀.n
  let one := allOnes n
  let mut b := b₀
  let mut acc := 0
  let mut c := one
  let mut l := 0
  let mut r := 0
  let mut el := 0
  let mut er := 0
  for _ in [0:p] do
    let (b', act, mR, mL) := b.step
    b := b'
    let W := max (blocks n l) (blocks n r) + 1
    let MR := copiesOf n W mR
    let ML := copiesOf n W mL
    let l' := push n l MR ML c
    let r' := push n r ML MR c
    c := one &&& under c mR mL l r
    l := l'
    r := r'
    el := el ||| r
    er := er ||| l
    let dl := b.l ^^^ b₀.l
    let dr := b.r ^^^ b₀.r
    let differ := (List.range 4).foldl (fun x j => x ||| (b.s[j]! ^^^ b₀.s[j]!))
      (unionOfBlocks n (r ||| dr ||| (el &&& dl)) &&& unionOfBlocks n (l ||| dl ||| (er &&& dr)))
    acc := acc ||| (act &&& (one ^^^ differ))
  return (b, acc)

/-- Keep the machines in `m`, moved to the front. -/
def Machines.keep (b : Machines) (m : Nat) : Machines :=
  let plan := gatherPlan b.n m
  let get := gather m plan
  let n := blocks 1 (get (allOnes b.n))
  let side (x : Nat) : Nat := Id.run do
    let w := blocks b.n x
    let mut x := x &&& copiesOf b.n w m
    for (s, move) in plan do
      let t := x &&& copiesOf b.n w move
      x := (x ^^^ t) ||| (t >>> s)
    let mut y := 0
    for k in [0:w] do y := y ||| (((x >>> (k * b.n)) &&& allOnes n) <<< (k * n))
    return y
  ⟨n, b.t.map get, b.u.map get, b.s.map get, side b.l, side b.r⟩

/-- Define the current instruction in twenty ways, and keep the copies that have to be considered
(see `Batch.expand` and `Batch.alive`). -/
def Machines.expand (b : Machines) : Machines :=
  let n := 20 * b.n
  let copy (x : Nat) : Nat := copiesOf b.n 20 x &&& allOnes n
  let pattern (p : Nat → Bool) : Nat :=
    (List.range 20).foldl (fun x j => if p j then x ||| (allOnes b.n <<< (j * b.n)) else x) 0
  let sel := b.current.map copy
  let digits := (Array.range 5).map fun p => pattern fun j => (j + 4).testBit p
  let states := (Array.range 5).map fun q => pattern fun j => j / 4 == q
  let side (x : Nat) : Nat := Id.run do
    let mut y := 0
    for k in [0:blocks b.n x] do
      y := y ||| (copy ((x >>> (k * b.n)) &&& allOnes b.n) <<< (k * n))
    return y
  let used := b.u.map copy
  let b' : Machines :=
    { n := n
      t := (Array.range 50).map fun i =>
        let y := copy b.t[i]!
        y ^^^ (sel[i % 10]! &&& (y ^^^ digits[i / 10]!))
      u := (Array.range 3).map fun i => used[i]! ||| states[i + 2]!
      s := b.s.map copy, l := side b.l, r := side b.r }
  b'.keep (states[0]! ||| states[1]! ||| states[2]! ||| (states[3]! &&& used[0]!) |||
    (states[4]! &&& used[1]!))

/-- The machines that wait at an undefined instruction, and those of them that have no other one. -/
def Machines.waiting (b : Machines) : Nat × Nat :=
  let sel := b.current
  let defined := (Array.range 10).map fun e => b.t[20 + e]! ||| b.t[30 + e]! ||| b.t[40 + e]!
  let wait := allOnes b.n ^^^ pick sel defined 0
  (wait, (List.range 10).foldl (fun x e => x &&& (sel[e]! ||| defined[e]!)) wait)

/-- The machines that the sieve does not decide (see `undecided`). -/
def Machines.undecided (b : Machines) (mirror : Bool) : Nat := Id.run do
  let one := allOnes b.n
  let bit (p e : Nat) (x : Bool) : Nat := if x then b.t[10 * p + e]! else one ^^^ b.t[10 * p + e]!
  let next (e c : Nat) : Nat :=
    bit 2 e ((c + 1).testBit 0) &&& bit 3 e ((c + 1).testBit 1) &&& bit 4 e ((c + 1).testBit 2)
  -- the entry for the symbol `a`, the state `q` and the target `j` has the number `30 a + 6 q + j`
  let mut R := Array.replicate 60 0
  let mut left := Array.replicate 100 0
  for e in [0:10] do
    let i := 30 * (e % 2) + 6 * (e / 2)
    for c in [0:5] do
      let m := next e c
      let right := m &&& bit 1 e (!mirror)
      R := R.set! (i + c) right
      for w in [0:2] do
        left := left.set! (10 * e + 2 * c + w) ((m ^^^ right) &&& bit 0 e (w == 1))
    R := R.set! (i + 5) (one ^^^ (b.t[20 + e]! ||| b.t[30 + e]! ||| b.t[40 + e]!))
  let mut bad := 0
  for round in [0:7] do
    let R₀ := R
    for a in [0:2] do
      let old := if round == 6 then R₀ else R
      for c in [0:5] do
        for w in [0:2] do
          for j in [0:6] do
            let mut x := if j == 5 then old[30 * a + 6 * c + 5]! else 0
            for q in [0:5] do x := x ||| (old[30 * a + 6 * c + q]! &&& old[30 * w + 6 * q + j]!)
            for e in [0:10] do
              let i := 30 * (e % 2) + 6 * (e / 2) + j
              let y := x &&& left[10 * e + 2 * c + w]!
              if round == 6 then bad := bad ||| (y ^^^ (y &&& old[i]!))
              else R := R.modify i (· ||| y)
  let mut acc := Array.replicate 5 0
  let meets (acc : Array Nat) (q : Nat) : Nat :=
    (List.range 5).foldl (fun x j => x ||| (R[6 * q + j]! &&& acc[j]!)) R[6 * q + 5]!
  for _ in [0:4] do acc := (Array.range 5).map (meets acc)
  return (List.range 5).foldl (fun x q => let y := meets acc q; x ||| (y ^^^ (y &&& acc[q]!)))
    (bad ||| acc[0]!)

/-- Search one level (see `level`): the machines that wait and those that still run. The stages are
given by the numbers of steps without and with a search for cycles, and whether there is a sieve. -/
def Machines.level (b : Machines) (stages : List (Nat × Nat × Bool)) : Machines × Machines :=
    Id.run do
  let mut b := b.expand
  for (p, r, sieve) in stages do
    let (b', acc) := (b.run p).loop r
    let (wait, last) := b'.waiting
    let m := allOnes b.n ^^^ (acc ||| last)
    b := b'.keep (if sieve then m &&& (wait ||| (b'.undecided false &&& b'.undecided true)) else m)
  let (wait, _) := b.waiting
  return (b.keep wait, b.keep (allOnes b.n ^^^ wait))

/-- The tables that are left after the levels `ls`, as one number (see `Hard.pack`). -/
def Machines.search (b : Machines) (ls : List (List (Nat × Nat × Bool))) : Nat := Id.run do
  let mut b := b
  let mut n := 0
  let mut t := Array.replicate 50 0
  for l in ls do
    let (w, d) := b.level l
    t := (Array.range 50).map fun i => t[i]! ||| (d.t[i]! <<< n)
    n := n + d.n
    b := w
  return n + ((List.range 50).foldl (fun x i => x ||| (t[i]! <<< (i * n))) 0 <<< 32)

/-- The machines `a` to `a + n - 1` of a batch that is given as one number (see `Batch.unpack`). -/
def Machines.ofBatch (x a n : Nat) : Machines :=
  let m := x % 2 ^ 32
  let ll := (x >>> 32) % 2 ^ 32
  let lr := (x >>> 64) % 2 ^ 32
  let column (i : Nat) : Nat := (x >>> (96 + i * m + a)) &&& allOnes n
  let side (i k : Nat) : Nat :=
    (List.range k).foldl (fun y j => y ||| (column (i + j) <<< (j * n))) 0
  ⟨n, (Array.range 50).map column, #[column 50, column 51, column 52],
    #[column 53, column 54, column 55, column 56], side 57 ll, side (57 + ll) lr⟩

end Cslib.BusyBeaverWanted.busyBeaverOnes_five_wanted.certify
