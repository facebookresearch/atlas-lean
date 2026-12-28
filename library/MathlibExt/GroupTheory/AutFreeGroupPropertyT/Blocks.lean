/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutFreeGroupPropertyT.Classes

/-!
# Sums of squares of vectors in an orbit

The vectors of the certificate are integer combinations of the orbit vectors of the points, moved by
signed permutations of the outer letters. This file defines the kernel computation that expands a
sum of squared norms of such vectors into inner products named by the double cosets of
`MathlibExt.GroupTheory.AutFreeGroupPropertyT.Classes`.

## Implementation notes

* The definitions use the recursors and the operations of `ℕ` and `ℤ` directly, because the kernel
  evaluates these forms fastest.
* Loops pass their state on to a continuation, and `force` evaluates each new coefficient before the
  next step, so that no unevaluated sums pile up.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AutFreeGroupPropertyT

open NielsenGeneration

/-! ### Kernel arithmetic -/

/-- The integer with code `c`, whose last bit is the sign: `a` for `c = 2 * a` and `-(a + 1)` for
`c = 2 * a + 1`. -/
def dec (c : ℕ) : ℤ :=
  Bool.rec (Int.negSucc (Nat.div c 2)) (Int.ofNat (Nat.div c 2)) (Nat.beq (Nat.mod c 2) 0)

/-- The numbers of a list packed into one number: their sum, with the number at position `i` shifted
by `352 * i` bits. -/
def join (l : List ℕ) : ℕ := List.rec 0 (fun a _ ih => Nat.add a (Nat.shiftLeft ih 352)) l

/-- The sum of `f i` over `i < k`. -/
def sumZ (f : ℕ → ℤ) (k : ℕ) : ℤ := Nat.rec (Int.ofNat 0) (fun i ih => Int.add (f i) ih) k

/-- The scalar product of two rows, whose entries are coded by fields of `32` bits. -/
def dot (a b : ℕ) : ℤ :=
  sumZ (fun i => Int.mul (dec (field 32 a i)) (dec (field 32 b i)))
    (Nat.succ (Nat.div (Nat.log2 a) 32))

/-- The value `k a`, in a form for which the kernel evaluates `a` first. -/
def force (a : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) a

/-- The value `k x` for an integer `x`, in a form for which the kernel evaluates `x` first. -/
noncomputable def forceZ (x : ℤ) (k : ℤ → Bool) : Bool :=
  Int.rec (fun a => force a fun a => k (Int.ofNat a))
    (fun a => force a fun a => k (Int.negSucc a)) x

/-- Binary trees of integers, which hold one coefficient for each class: the binary digits of the
class `q`, lowest first, lead to its leaf, to the left for `0` and to the right for `1`. -/
inductive CTree
  /-- A single coefficient. -/
  | leaf (c : ℤ) : CTree
  /-- The coefficients of the even classes in `l` and of the odd classes in `r`. -/
  | node (l r : CTree) : CTree

/-- Add `x` to the coefficient of the class `q` and pass the tree on to `k`. -/
noncomputable def CTree.upd (T : CTree) : ℕ → ℤ → (CTree → Bool) → Bool :=
  CTree.rec (fun c _ x k => forceZ (Int.add c x) fun c => k (.leaf c))
    (fun l r hl hr q x k => Bool.rec (hr (Nat.div q 2) x fun r => k (.node l r))
      (hl (Nat.div q 2) x fun l => k (.node l r)) (Nat.beq (Nat.mod q 2) 0)) T

/-! ### Families of vectors -/

/-- The kind of each outer function, which says on which middle factors it is defined: `0` for the
identity alone, `1` for the signed outer letters, `2` for the pairs of signed outer letters, `3` for
the Klein four-group. -/
def kindL : List ℕ := [0, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3]

/-- The number of middle factors of each kind. -/
def cntL : List ℕ := [1, 8, 48, 4]

/-- The index of the first middle factor of each kind. -/
def midL : List ℕ := [0, 0, 8, 56]

/-- The index of the first point of each kind. -/
def offL : List ℕ := [0, 29, 76, 79]

/-- The number of points of each kind. -/
def numL : List ℕ := [21, 39, 3, 28]

/-- The type of a pair of kinds `a`, `b` at position `4 * a + b`; `7` when the pair is not used. -/
def pairL : List ℕ := [0, 1, 2, 7, 7, 3, 7, 7, 7, 4, 5, 7, 7, 7, 7, 6]

/-- The kind of the first member of each pair type. -/
def fstL : List ℕ := [0, 0, 0, 1, 2, 2, 3]

/-- The kind of the second member of each pair type. -/
def sndL : List ℕ := [0, 1, 2, 1, 1, 2, 3]

/-- The number of class indices of each pair type. -/
def nclL : List ℕ := [1, 1, 1, 3, 8, 48, 4]

/-- The row length of the table of each pair type, `0` for a triangular table. -/
def rowL : List ℕ := [0, 39, 3, 0, 39, 3, 0]

/-- The table of each pair type. -/
def tabL : List (List ℕ) := [aaT, abT, acT, bbT, cbT, ccT, ttT]

/-- The value of the outer function `φ` at `x`. -/
def outv (φ x : ℕ) : ℤ := dec (field 4 (nth 0 outF φ) x)

/-- The action of a permutation `σ` of the digits on the index `w` of a signed outer letter (kind
`b = 1`) or of a pair of signed outer letters (kind `b = 2`), and `0` for other kinds. -/
def act (b : ℕ) (σ : ℕ → ℕ) (w : ℕ) : ℕ :=
  Bool.rec
    (Bool.rec 0 ((fun x y => Nat.add (Nat.mul 6 x) (Bool.rec (Nat.sub y 2) y
        (Nat.blt (Nat.div y 2) (Nat.div x 2))))
      (Nat.sub (σ (HF (Nat.add 8 w) 6)) 6) (Nat.sub (σ (HF (Nat.add 8 w) 8)) 6)) (Nat.beq b 2))
    (Nat.sub (σ (Nat.add w 6)) 6) (Nat.beq b 1)

/-- The index of the product of the middle factor `x` of the first kind and the middle factor `w` of
the second kind, for the pair type `c`: the middle factor of the second kind that agrees with this
product on the letters of the points of the second kind. -/
def mm (c x w : ℕ) : ℕ :=
  Bool.rec (act (nth 0 sndL c) (HF (Nat.add (nth 0 midL (nth 0 fstL c)) x)) w) (Nat.xor x w)
    (Nat.beq c 6)

/-- The class index of the middle factor `w` for the pair type `c`: `0` for `c < 3`, the smaller of
`w` and `2` for `c = 3`, and `w` otherwise. -/
def red (c w : ℕ) : ℕ :=
  Bool.rec (Bool.rec w (Bool.rec w 2 (Nat.ble 2 w)) (Nat.beq c 3)) 0 (Nat.blt c 3)

/-- The inverse of the map `mm c x` on the indices of the middle factors of the second kind. -/
def mmInv (c x w : ℕ) : ℕ :=
  Bool.rec (act (nth 0 sndL c) (HB (Nat.add (nth 0 midL (nth 0 fstL c)) x)) w) (Nat.xor x w)
    (Nat.beq c 6)

/-- The index of a signed permutation that takes the middle factor `red c w` to the middle factor
`w`, for the pair type `c`. -/
def shift (c w : ℕ) : ℕ := nth 0 [0, w, Nat.add 8 w, Bool.rec 0 (Nat.add w 6) (Nat.ble 2 w)] c

/-- The multiplicity of the class index `r` for the pair type `c` and the outer functions `φ` and
`ψ`: the sum of `outv φ x * outv ψ (mm c x w)` over all middle factors `x` and `w` with
`red c w = r`. -/
def mult (c φ ψ r : ℕ) : ℤ :=
  sumZ (fun w => Bool.rec (Int.ofNat 0)
      (sumZ (fun x => Int.mul (outv φ x) (outv ψ (mm c x w))) (nth 0 cntL (nth 0 fstL c)))
      (Nat.beq (red c w) r))
    (nth 0 cntL (nth 0 sndL c))

/-- The entry `i` of a table, whose numbers hold `18` entries of `20` bits each. -/
def item (T : List ℕ) (i : ℕ) : ℕ := field 20 (nth 0 T (Nat.div i 18)) (Nat.mod i 18)

/-- The position of the pair `i ≤ j` in a triangular table. -/
def tri (i j : ℕ) : ℕ := Nat.add (Nat.div (Nat.mul j (Nat.succ j)) 2) i

/-- The table entry for the pair type `c`, the points `i` and `j` and the class index `r`. -/
def entryT (c i j r : ℕ) : ℕ :=
  item (nth [] tabL c)
    (Nat.add (Nat.mul (nth 0 nclL c) (Nat.rec (tri i j)
      (fun s _ => Nat.add (Nat.mul (Nat.succ s) i) j) (nth 0 rowL c))) r)

/-- Add `x` times the inner product of two vectors to the tree: for each class index `r < k`, the
multiple `x * mult c φ ψ r` of the class in the table entry `entryT c i j r`. The vectors have the
outer functions `φ`, `ψ` and the points `i`, `j`, and `c` is their pair type. -/
noncomputable def addG (c φ ψ i j : ℕ) (x : ℤ) (k : ℕ) : CTree → (CTree → Bool) → Bool :=
  Nat.rec (fun t f => f t) (fun r ih t f =>
    (fun m => Bool.rec (t.upd (Nat.mod (entryT c i j r) 256) (Int.mul x m) fun t => ih t f) (ih t f)
      (Int.rec (fun a => Nat.beq a 0) (fun _ => false) m)) (mult c φ ψ r)) k

/-- A point of a block: outer function, point index and row. -/
abbrev Pnt := ℕ × ℕ × ℕ

/-- The pair type of two points of a block, and `7` when the pair is not used. -/
def ptype (p q : Pnt) : ℕ :=
  nth 7 pairL (Nat.add (Nat.mul 4 (nth 0 kindL p.1)) (nth 0 kindL q.1))

/-- The test whether the tables cover two points of a block: their pair type is used, their point
indices are in range, and the first index is at most the second one if the table is triangular. -/
def valid (p q : Pnt) : Bool :=
  (fun c => Nat.blt c 7 && Nat.blt p.2.1 (nth 0 numL (nth 0 fstL c)) &&
    Nat.blt q.2.1 (nth 0 numL (nth 0 sndL c)) &&
    Bool.rec true (Nat.ble p.2.1 q.2.1) (Nat.beq (nth 0 rowL c) 0)) (ptype p q)

/-- Add `x` times the inner product of the vectors of the points `p` and `q` to the tree `t` and
pass the tree on to `f`; the result is `false` if the tables do not cover the points. -/
noncomputable def addP (p q : Pnt) (x : ℤ) (t : CTree) (f : CTree → Bool) : Bool :=
  Bool.rec false
    (force (ptype p q) fun c => force p.1 fun φ => force q.1 fun ψ => force p.2.1 fun i =>
      force q.2.1 fun j => forceZ x fun x => addG c φ ψ i j x (nth 0 nclL c) t f)
    (valid p q)

/-- Add the products of the point `p` with the points `q` of a list to the tree: the inner product
of their vectors times `2 * dot p.2.2 q.2.2`. -/
noncomputable def cross (p : Pnt) (P : List Pnt) : CTree → (CTree → Bool) → Bool :=
  List.rec (fun t f => f t) (fun q _ ih t f =>
    addP p q (Int.mul 2 (dot p.2.2 q.2.2)) t fun t => ih t f) P

/-- Add the sum of squares of a block to the tree: for each point `p`, the inner product of its
vector with itself times `dot p.2.2 p.2.2`, and its products `cross` with the later points. -/
noncomputable def quad (P : List Pnt) : CTree → (CTree → Bool) → Bool :=
  List.rec (fun t f => f t) (fun p P ih t f =>
    addP p p (dot p.2.2 p.2.2) t fun t => cross p P t fun t => ih t f) P

/-- The points of a block of the data: each row, joined to one number, with its outer function and
with its position as the point index. -/
def pnts (l : List (ℕ × List (List ℕ))) : List Pnt :=
  List.rec [] (fun p _ ih => List.rec (fun _ => ih) (fun r _ ih' i =>
    (p.1, i, join r) :: ih' (Nat.succ i)) p.2 0) l

/-- The tree of depth `d` with zero coefficients. -/
def zeroT (d : ℕ) : CTree := Nat.rec (.leaf (Int.ofNat 0)) (fun _ t => .node t t) d

/-- Add `x` to the tree for each of the first `k` entries of a table, at the class of the entry. -/
noncomputable def addT (T : List ℕ) (x : ℤ) (k : ℕ) : CTree → (CTree → Bool) → Bool :=
  Nat.rec (fun t f => f t) (fun i ih t f => t.upd (Nat.mod (item T i) 256) x fun t => ih t f) k

/-- The test whether all coefficients of a tree are non-negative. -/
noncomputable def CTree.nonneg (T : CTree) : Bool :=
  CTree.rec (fun c => Int.rec (fun _ => true) (fun _ => false) c)
    (fun _ _ a b => Bool.rec false b a) T

/-- The sum of the coefficients of a tree. -/
noncomputable def CTree.sum (T : CTree) : ℤ := CTree.rec (fun c => c) (fun _ _ a b => Int.add a b) T

/-- The conjunction of two tests. -/
def both (a b : Bool) : Bool := Bool.rec false b a

/-! ### Checks of the tables -/

/-- The number of letters on which the points of each kind act. -/
def lettersL : List ℕ := [2, 3, 4, 4]

/-- The test whether, for the pair type `c` and every middle factor `x` of the first kind, `mm c x`
is a permutation of the middle factors of the second kind with inverse `mmInv c x`. -/
def chkPerm (c : ℕ) : Bool :=
  allB (fun x => allB (fun w => both (both (Nat.blt (mm c x w) (nth 0 cntL (nth 0 sndL c)))
      (Nat.blt (mmInv c x w) (nth 0 cntL (nth 0 sndL c))))
      (both (Nat.beq (mmInv c x (mm c x w)) w) (Nat.beq (mm c x (mmInv c x w)) w)))
    (nth 0 cntL (nth 0 sndL c))) (nth 0 cntL (nth 0 fstL c))

/-- The test whether, for the pair type `c` and all middle factors `x` of the first and `w` of the
second kind, the middle factor `mm c x w` agrees with the product of `x` and `w` on the letters of
the points of the second kind. -/
def chkMul (c : ℕ) : Bool :=
  allB (fun x => allB (fun w => allB (fun k =>
      Nat.beq (HF (Nat.add (nth 0 midL (nth 0 sndL c)) (mm c x w)) (Nat.add (Nat.mul 2 k) 2))
        (HF (Nat.add (nth 0 midL (nth 0 fstL c)) x)
          (HF (Nat.add (nth 0 midL (nth 0 sndL c)) w) (Nat.add (Nat.mul 2 k) 2))))
      (nth 0 lettersL (nth 0 sndL c)))
    (nth 0 cntL (nth 0 sndL c))) (nth 0 cntL (nth 0 fstL c))

/-- The test of the class indices for the pair type `c`: for every middle factor `w` of the second
kind, `red c w` is in range, the signed permutation `shift c w` fixes the letters of the points of
the first kind, and its product with the middle factor `red c w` agrees with `w` on the letters of
the points of the second kind. -/
def chkRed (c : ℕ) : Bool :=
  allB (fun w => both (Nat.blt (red c w) (nth 0 nclL c)) (both
      (allB (fun k =>
        Nat.beq (HF (Nat.add (nth 0 midL (nth 0 sndL c)) w) (Nat.add (Nat.mul 2 k) 2))
          (HF (shift c w)
            (HF (Nat.add (nth 0 midL (nth 0 sndL c)) (red c w)) (Nat.add (Nat.mul 2 k) 2))))
        (nth 0 lettersL (nth 0 sndL c)))
      (allB (fun k => Nat.beq (HF (shift c w) (Nat.add (Nat.mul 2 k) 2)) (Nat.add (Nat.mul 2 k) 2))
        (nth 0 lettersL (nth 0 fstL c)))))
    (nth 0 cntL (nth 0 sndL c))

/-- The test of the products in the Klein four-group: for its elements `a`, `b` and the element `c`
that stands for `a * b`, and for each of the `28` points `q` of the last kind,
`q⁻¹ * b⁻¹ * a⁻¹ * c * q` sends the first six generators to single letters. -/
def chkKlein : Bool :=
  allB (fun x => allB (fun w => allB (fun j => chkL [F (Nat.add 79 j),
    F (kpt (Nat.add 56 (Nat.xor x w))), B (kpt (Nat.add 56 x)), B (kpt (Nat.add 56 w)),
    B (Nat.add 79 j)]) 28) 4) 4

/-- The test whether every point `i` sends the digits below `bound i` to words in these digits. -/
def chkLetters : Bool :=
  allB (fun i => allB (fun d => allB (fun k => Nat.blt (field 4 (F i d) k) (bound i)) 4)
    (bound i)) 118

/-- The test `ent` of all entries of the table of the pair type `c`. -/
def chkTable (c : ℕ) : Bool :=
  allB (fun j => allB (fun i => allB (fun r =>
      ent (Nat.add (nth 0 offL (nth 0 fstL c)) i) (Nat.add (nth 0 midL (nth 0 sndL c)) r)
        (Nat.add (nth 0 offL (nth 0 sndL c)) j) (entryT c i j r))
      (nth 0 nclL c))
      (Bool.rec (nth 0 numL (nth 0 fstL c)) (Nat.succ j) (Nat.beq (nth 0 rowL c) 0)))
    (nth 0 numL (nth 0 sndL c))

/-- The test of the tables `ssT`, `sBT` and `sCT` of the transvections and their products, which
includes that all `24` transvections lie in the class `1`. -/
def chkTarget : Bool :=
  both (allB (fun i => both (Nat.beq (Nat.mod (item ssT i) 256) 1)
      (ent 0 0 (nth 0 [21, 68, 110] (Nat.div i 8) + Nat.mod i 8) (item ssT i))) 24)
    (allB (fun i => allB (fun j =>
      both (ent (Nat.add 21 i) 0 (Nat.add 68 j) (item sBT (Nat.add (Nat.mul 8 i) j)))
        (ent (Nat.add 21 i) 0 (Nat.add 110 j) (item sCT (Nat.add (Nat.mul 8 i) j)))) 8) 8)

end MathlibExt.GroupTheory.AutFreeGroupPropertyT
