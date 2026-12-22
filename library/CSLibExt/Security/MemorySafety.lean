/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Denumerable
public import Mathlib.Data.Finmap
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.PFun

/-!
# A language with opaque block identifiers

`X` names local variables and `I` names blocks. `Denumerable I` expresses countable infinity;
the equality tests for finite maps and comparisons can be supplied classically for any types.
`State.blocks`, `State.ids`, `State.vars` and `Cmd.vars` are finite sets, so the disjointness
condition of a frame rule is Mathlib's `Disjoint`. Errors are outcomes; divergence is the
absence of an outcome in `Cmd.denote`.

## References

* [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*, POST 2018
  (§§2, 3.1, Figs. 1–2; Appendix, Figs. 3–6 and final paragraph)][azevedo2018memoryv3].
-/

@[expose] public section

namespace Cslib.Security.MemorySafety

/-- Values distinguish integers, booleans, the invalid pointer and block-offset pairs.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§2, Fig. 1; Appendix, Fig. 3)][azevedo2018memoryv3]. -/
inductive Value (I : Type*) where
  | int (n : ℤ)
  | bool (b : Bool)
  | nil
  | ptr (block : I) (offset : ℤ)
  deriving DecidableEq

/-- A local store and a heap, both finite partial maps. There is no contiguity condition on
heap domains, and the invalid pointer is not a heap key.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§2, Fig. 1)][azevedo2018memoryv3]. -/
structure State (X I : Type*) where
  locals : Finmap (fun _ : X => Value I)
  heap : Finmap (fun _ : I × ℤ => Value I)

/-- A terminating command returns either a state or a fatal error.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§2, Fig. 1)][azevedo2018memoryv3]. -/
inductive Outcome (X I : Type*) where
  | ok (s : State X I)
  | error

/-- The seven binary operations available in expressions.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(Appendix, Fig. 3)][azevedo2018memoryv3]. -/
inductive BinOp where
  | add | mul | sub | eq | le | and | or

/-- Expressions have no block literals or heap accesses. The unary operations are boolean
negation and extraction of a pointer's offset.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(Appendix, Fig. 3)][azevedo2018memoryv3]. -/
inductive Expr (X : Type*) where
  | var (x : X)
  | int (n : ℤ)
  | bool (b : Bool)
  | nil
  | bin (op : BinOp) (left right : Expr X)
  | not (e : Expr X)
  | offset (e : Expr X)

/-- Commands comprise local assignment, heap load and store, allocation and deallocation,
skip, branching, iteration and sequencing.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§2, Fig. 1; Appendix, Fig. 3)][azevedo2018memoryv3]. -/
inductive Cmd (X : Type*) where
  | assign (x : X) (e : Expr X)
  | load (x : X) (address : Expr X)
  | store (address value : Expr X)
  | alloc (x : X) (size : Expr X)
  | free (address : Expr X)
  | skip
  | ite (guard : Expr X) (yes no : Cmd X)
  | while (guard : Expr X) (body : Cmd X)
  | seq (first second : Cmd X)

variable {X I : Type*}

/-- Variables defined in the local store, including those bound to `nil`.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§3.1, Fig. 2)][azevedo2018memoryv3]. -/
def State.vars (s : State X I) : Finset X := s.locals.keys

/-- Rename the block component of a pointer, leaving all other values alone.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§3.1, Fig. 2 and footnote 6)][azevedo2018memoryv3]. -/
def Value.rename (π : Equiv.Perm I) : Value I → Value I
  | .ptr i n => .ptr (π i) n
  | v => v

variable [DecidableEq X] [DecidableEq I]

/-- State union takes the first binding at each key, separately for locals and heap cells.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§3.1, Fig. 2)][azevedo2018memoryv3]. -/
instance instUnionState : Union (State X I) where
  union s t := ⟨s.locals ∪ t.locals, s.heap ∪ t.heap⟩

/-- A live block is one for which the heap has a cell at some integer offset.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§3.1, Fig. 2)][azevedo2018memoryv3]. -/
def State.blocks (s : State X I) : Finset I := s.heap.keys.image Prod.fst

/-- Live blocks together with all pointer targets in both stores, even dangling targets.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§3.1, Fig. 2)][azevedo2018memoryv3]. -/
def State.ids (s : State X I) : Finset I :=
  let target : Option (Value I) → Finset I
    | some (.ptr i _) => {i}
    | _ => ∅
  s.blocks ∪ s.locals.keys.biUnion (fun x => target (s.locals.lookup x)) ∪
    s.heap.keys.biUnion (fun p => target (s.heap.lookup p))

/-- Apply a permutation to every block identifier in the state. The heap at `(i, n)` in the
new state comes from `(π⁻¹ i, n)` in the old one; stored pointers in both maps move forward.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§3.1, Fig. 2 and footnote 6)][azevedo2018memoryv3]. -/
def State.rename (π : Equiv.Perm I) (s : State X I) : State X I where
  locals := Finmap.keysLookupEquiv.symm
    ⟨(s.locals.keys, fun x => (s.locals.lookup x).map (Value.rename π)), by
      intro x
      simp [Finmap.lookup_isSome, Finmap.mem_keys]⟩
  heap := Finmap.keysLookupEquiv.symm
    ⟨(s.heap.keys.image fun p => (π p.1, p.2),
      fun p => (s.heap.lookup (π.symm p.1, p.2)).map (Value.rename π)), by
      rintro ⟨i, n⟩
      simp [Finmap.lookup_isSome, Finmap.mem_keys, Finset.mem_image, ← π.eq_symm_apply]⟩

/-- All variables mentioned by an expression.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§3.1, Fig. 2; Appendix, Fig. 3)][azevedo2018memoryv3]. -/
def Expr.vars : Expr X → Finset X
  | .var x => {x}
  | .int _ | .bool _ | .nil => ∅
  | .bin _ a b => a.vars ∪ b.vars
  | .not e | .offset e => e.vars

/-- Local variables occurring in a command, including destinations and both branches.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§3.1, Fig. 2; Appendix, Fig. 3)][azevedo2018memoryv3]. -/
def Cmd.vars : Cmd X → Finset X
  | .assign x e | .load x e | .alloc x e => insert x e.vars
  | .store a b => a.vars ∪ b.vars
  | .free e => e.vars
  | .skip => ∅
  | .ite e c d => e.vars ∪ c.vars ∪ d.vars
  | .while e c => e.vars ∪ c.vars
  | .seq c d => c.vars ∪ d.vars

/-- Equality compares any two values, including both components of pointers. Addition allows
an integer on either side of a pointer; subtraction allows only pointer minus integer or two
integers. Multiplication and ordering require integers, and the logical operations require
booleans. Unsupported combinations give `nil`.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(Appendix, Fig. 4)][azevedo2018memoryv3]. -/
def BinOp.eval : BinOp → Value I → Value I → Value I
  | .eq, v, w => .bool (decide (v = w))
  | .add, .int m, .int n => .int (m + n)
  | .add, .ptr i m, .int n | .add, .int m, .ptr i n => .ptr i (m + n)
  | .sub, .int m, .int n => .int (m - n)
  | .sub, .ptr i m, .int n => .ptr i (m - n)
  | .mul, .int m, .int n => .int (m * n)
  | .le, .int m, .int n => .bool (decide (m ≤ n))
  | .and, .bool b, .bool c => .bool (b && c)
  | .or, .bool b, .bool c => .bool (b || c)
  | _, _, _ => .nil

/-- Total expression evaluation. Constants denote themselves; absent variables and ill-typed
unary operations give `nil`. Negation acts on booleans and `offset` returns the integer part
of a pointer without consulting the heap. Binary expressions use `BinOp.eval`.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(Appendix, Fig. 4)][azevedo2018memoryv3]. -/
def Expr.eval (s : State X I) : Expr X → Value I
  | .var x => (s.locals.lookup x).getD .nil
  | .int n => .int n
  | .bool b => .bool b
  | .nil => .nil
  | .bin op a b => op.eval (a.eval s) (b.eval s)
  | .not e => match e.eval s with
    | .bool b => .bool (!b)
    | _ => .nil
  | .offset e => match e.eval s with
    | .ptr _ n => .int n
    | _ => .nil

/-- Remove the entire fiber of `i` from the heap, without clearing any local pointers.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(Appendix, Fig. 6)][azevedo2018memoryv3]. -/
def State.eraseBlock (s : State X I) (i : I) : State X I where
  locals := s.locals
  heap := Finmap.keysLookupEquiv.symm
    ⟨(s.heap.keys.filter fun p => p.1 ≠ i, fun p => if p.1 = i then none else s.heap.lookup p), by
      intro p
      by_cases h : p.1 = i <;> simp [h, Finmap.lookup_isSome, Finmap.mem_keys]⟩

variable [Denumerable I]

/-- Select an identifier outside all identifiers of the input state, using only that finite set.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§2; Appendix, Fig. 6)][azevedo2018memoryv3]. -/
noncomputable def State.fresh (s : State X I) : { i // i ∉ s.ids } :=
  Classical.indefiniteDescription _ (Infinite.exists_notMem_finset s.ids)

/-- Bind `x` to the fresh base pointer and initialize precisely the new offsets in `[0,n)`
to integer zero. A nonpositive size therefore binds the pointer but adds no cells.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§2; Appendix, Fig. 6)][azevedo2018memoryv3]. -/
noncomputable def State.allocate (s : State X I) (x : X) (n : ℤ) : State X I :=
  let i := s.fresh.val
  let cells : Finmap (fun _ : I × ℤ => Value I) := Finmap.keysLookupEquiv.symm
    ⟨({i} ×ˢ Finset.Ico 0 n, fun p =>
      if p.1 = i ∧ 0 ≤ p.2 ∧ p.2 < n then some (.int 0) else none), by
      intro p
      simp only [Finset.mem_product, Finset.mem_singleton, Finset.mem_Ico]
      split <;> simp_all⟩
  ⟨s.locals.insert x (.ptr i 0), cells ∪ s.heap⟩

/-- Command denotation, with `Part.none` for divergence and `Part.some .error` for failure.
Assignment updates a local. Loads and stores require a pointer to a defined cell. Allocation
requires an integer and uses `State.allocate`; `free` requires offset zero and a live block,
not necessarily a cell at zero. Skip preserves the state. Sequence continues only on success.
Both control constructs reject nonboolean guards; a true loop guard runs the body before the
next test. `PFun.fix` iterates until a false guard or an error, propagating divergence.

This gives the ordinary outcome directly, omitting the auxiliary allocation log. For `while`
we follow the standard iteration described in the Appendix's final paragraph. In Fig. 5,
`bind` applies its first argument to the state returned by its second argument. Thus Fig. 6
runs the left command of a sequence first, but its displayed loop clause would run the
recursive call before the body.

Source: [A. Azevedo de Amorim, C. Hrițcu and B. C. Pierce, *The Meaning of Memory Safety*
(§2; Appendix, Fig. 5, Fig. 6 except the loop's bind order,
and final paragraph)][azevedo2018memoryv3]. -/
noncomputable def Cmd.denote : Cmd X → State X I → Part (Outcome X I)
  | .assign x e, s => Part.some (.ok { s with locals := s.locals.insert x (e.eval s) })
  | .load x e, s => match e.eval s with
    | .ptr i n => match s.heap.lookup (i, n) with
      | some v => Part.some (.ok { s with locals := s.locals.insert x v })
      | none => Part.some .error
    | _ => Part.some .error
  | .store a e, s => match a.eval s with
    | .ptr i n => if (i, n) ∈ s.heap then
        Part.some (.ok { s with heap := s.heap.insert (i, n) (e.eval s) })
      else Part.some .error
    | _ => Part.some .error
  | .alloc x e, s => match e.eval s with
    | .int n => Part.some (.ok (s.allocate x n))
    | _ => Part.some .error
  | .free e, s => match e.eval s with
    | .ptr i 0 => if i ∈ s.blocks then Part.some (.ok (s.eraseBlock i)) else Part.some .error
    | _ => Part.some .error
  | .skip, s => Part.some (.ok s)
  | .ite e c d, s => match e.eval s with
    | .bool true => c.denote s
    | .bool false => d.denote s
    | _ => Part.some .error
  | .while e c, s => PFun.fix (fun t => match e.eval t with
    | .bool false => Part.some (.inl (.ok t))
    | .bool true => Part.map (fun | .ok u => .inr u | .error => .inl .error) (c.denote t)
    | _ => Part.some (.inl .error)) s
  | .seq c d, s => (c.denote s).bind fun
    | .ok t => d.denote t
    | .error => Part.some .error

end Cslib.Security.MemorySafety
