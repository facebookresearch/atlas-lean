/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Logics.Propositional.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# Depth-first evaluation of a quantified Boolean formula

Keep one frame per assigned variable. A left frame encodes a false assignment; a right frame
encodes a true assignment and the left result. On return from the right, combine the two results
and pop. The matrix is read-only postfix code. No recursive formula restrictions are stored.
-/

@[expose] public section

namespace Cslib.Complexity.QuantifierWorkspace

open Cslib.Logic.PL
private abbrev Op (n : ℕ) := Fin n ⊕ Fin 4
/-- **Truth value of a propositional matrix under an assignment.**
For an assignment $r$ of Booleans to the variables, an atom takes its assigned value and falsum
is false. Conjunction and disjunction are the Boolean and and or of the two values, and an
implication is false exactly when its premise is true and its conclusion false.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§2.3.1, p. 45, <https://theory.cs.princeton.edu/complexity/book.pdf>, defines the value
$\varphi(z)$ of a Boolean formula when its variables take the values $z$; the proof of
Theorem 4.11, p. 81, also allows the constants 0 and 1 in the matrix. The recursion over Cslib's
`Proposition` constructors is defined here. -/
def val {n} (r : Fin n → Bool) : Proposition (Fin n) → Bool
  | .atom i => r i
  | .falsum => false
  | .and p q => val r p && val r q
  | .or p q => val r p || val r q
  | .imp p q => !(val r p) || val r q

/-- **Read-only postfix matrix code.**
For a propositional matrix on $n$ variables, encode each variable by its index in the left tag.
Right tags zero to three denote false, conjunction, disjunction and implication respectively.
Binary connectives follow both operands. Index zero denotes the innermost quantified variable.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.3, proof of Theorem 4.11, footnote 2, p. 81,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text gives linear workspace by sharing a partial assignment across calls. The read-only
postfix code is defined here. -/
def emit {n : ℕ} : Proposition (Fin n) → List (Fin n ⊕ Fin 4)
  | .atom i => [.inl i]
  | .falsum => [.inr 0]
  | .and p q => emit p ++ emit q ++ [.inr 1]
  | .or p q => emit p ++ emit q ++ [.inr 2]
  | .imp p q => emit p ++ emit q ++ [.inr 3]

private def opStep {n} (r : Fin n → Bool) (s : List Bool) : Op n → List Bool
  | .inl i => r i :: s
  | .inr g => if g = 0 then false :: s else match s with
    | y::x::t => (if g = 1 then x && y else if g = 2 then x || y else !x || y) :: t
    | _ => []
private theorem fold_code {n} (r : Fin n → Bool) (f : Proposition (Fin n)) (s : List Bool) :
    (emit f).foldl (opStep r) s = val r f :: s := by
  induction f generalizing s with
  | atom | falsum => rfl
  | and _ _ h g | or _ _ h g | imp _ _ h g =>
    simp only [emit,List.foldl_append,h,g,List.foldl_cons,List.foldl_nil]; rfl
private theorem op_bound {n} (r : Fin n → Bool) (l : List (Op n)) (s : List Bool) :
    (l.foldl (opStep r) s).length ≤ s.length + l.length := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    have one : (opStep r s x).length ≤ s.length+1 := by
      rcases x with i | g
      · rfl
      · by_cases hg : g = 0
        · simp [opStep,hg]
        · cases s with
          | nil => simp [opStep,hg]
          | cons a s => cases s <;> simp [opStep,hg]
    have := ih (opStep r s x); simp only [List.foldl_cons,List.length_cons]; omega

private abbrev Frames := List (Option Bool)
private inductive Control where | enter (s : Frames) | ret (s : Frames) (b : Bool)
private def stack : Control → Frames | .enter s | .ret s _ => s
/-- **Combining the two branches of one quantifier.**
For an existential quantifier (flag true) return the or of the two branch values; for a
universal quantifier (flag false) return their and.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.3, pp. 79–80 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The Boolean flag for the quantifier type is defined here. -/
def quant (ex a b : Bool) := if ex then a || b else a && b
/-- **The quantifier recursion.**
Fix a prefix $p$ read outermost first and an evaluator `matrix` on lists of assigned bits. With
$d$ quantifiers still to place and the list $r$ of bits assigned so far, newest first: for
$d=0$ return `matrix r`. Otherwise take the quantifier flag of $p$ at position equal to the
length of $r$ (false, i.e. universal, when that position is out of range), and combine by `quant`
the recursions on $d-1$ with false and with true put in front of $r$.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.3, pp. 79–80, and the proof of Theorem 4.11 (algorithm A), p. 81, with its footnote 2,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Algorithm A is this recursion: for ∃ it
accepts when at least one of the two recursive calls, with the variable set to 0 and to 1,
accepts, and for ∀ when both do; footnote 2 runs it over a shared partial assignment. The
representation of the assignment as a list of bits, newest first, with the flag read at the
list's length (universal past the end of the prefix), is defined here. -/
def interp (p : List Bool) (matrix : List Bool → Bool) : ℕ → List Bool → Bool
  | 0,r => matrix r
  | d+1,r => quant (p[r.length]?.getD false) (interp p matrix d (false::r))
      (interp p matrix d (true::r))
/-- **Reading a variable from an assignment list.**
Variable $i$ takes the entry of the list $s$ at position $i$ (newest first), and false when $s$
has no such entry.

Source: this convention is defined here. -/
def lookup {n} (s : List Bool) (i : Fin n) := s[i.val]?.getD false

/-- **Truth of a prenex Boolean formula.**
Read a prefix from outermost to innermost, with true for an existential and false for a universal
quantifier. Quantify one Boolean per position and combine its two possible outcomes by or or and.
At the matrix, variable zero names the last assigned bit; larger indices move outwards. The
value is `interp p (fun r => val (lookup r) f) p.length []`.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.3, pp. 79–80 (not read; unverified),
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The encoding is defined here: a `Bool` prefix with true for an existential quantifier, index
zero for the innermost variable, and a matrix in Cslib's `Proposition (Fin n)`. -/
def truth (p : List Bool) (f : Proposition (Fin p.length)) :=
  interp p (fun r => val (lookup r) f) p.length []

private def tick (p : List Bool) (leaf : Frames → Bool) : Control → Control
  | .enter s => if s.length < p.length then .enter (none::s) else .ret s (leaf s)
  | .ret [] b => .ret [] b
  | .ret (none::s) b => .enter (some b::s)
  | .ret (some a::s) b => .ret s (quant (p[s.length]?.getD false) a b)
private def ticks : ℕ → ℕ | 0 => 1 | d+1 => 1 + ticks d + 1 + ticks d + 1
private theorem tick_count (n : ℕ) : ticks n + 3 = 4 * 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ticks,pow_succ]; omega
private theorem returns (p : List Bool) (mat : List Bool → Bool) (s : Frames) (d : ℕ)
    (h : s.length + d = p.length) :
    (tick p (fun t => mat (t.map Option.isSome)))^[ticks d] (.enter s) =
      .ret s (interp p mat d (s.map Option.isSome)) := by
  induction d generalizing s with
  | zero =>
    simp only [ticks,Function.iterate_one,tick,show ¬s.length < p.length by omega,ite_false,interp]
  | succ d ih =>
    let f := tick p (fun t => mat (t.map Option.isSome))
    have left := ih (none::s) (by simp; omega)
    let a := interp p mat d (false :: s.map Option.isSome)
    have right := ih (some a::s) (by simp; omega)
    change f^[ticks (d+1)] _ = _
    rw [ticks,show 1+ticks d+1+ticks d+1 = 1+(ticks d+(1+(ticks d+1))) by omega]
    simp only [Function.iterate_add_apply,Function.iterate_one]
    have enter : f (.enter s) = .enter (none::s) := by
      simp [f,tick,show s.length < p.length by omega]
    rw [enter,left]
    change f (f^[ticks d] (.enter (some a::s))) = _
    rw [right]; simp [f,tick,interp,a]

private def matrix {n} (code : List (Op n)) (s : Frames) : Bool :=
  (code.foldl (opStep fun i => (s[i.val]?.join).isSome) []).head?.getD false
private theorem leaf_ok {n} (f : Proposition (Fin n)) (s : Frames) :
    matrix (emit f) s = val (lookup (s.map Option.isSome)) f := by
  simp only [matrix,fold_code,List.head?_cons,Option.getD_some]; congr 1; funext i
  simp only [lookup,List.getElem?_map]; cases s[i.val]? with
  | none => rfl
  | some z => cases z <;> rfl
private def machine (p : List Bool) (code : List (Op p.length)) := tick p (matrix code)

/-- **Run the depth-first evaluator for a given clock.**
On a fixed prefix and read-only postfix matrix, begin in descent mode with no frames. Each tick
either descends, evaluates one entire matrix at a leaf, switches from a left branch to a right
branch, or returns a combined verdict. Output a bit only at a root return. Thereafter the machine
stays put. The clock counts traversal ticks, not individual matrix instructions.

Source: explicit traversal defined here for Arora–Barak, 8 January 2007 joint web draft, §4.3,
Theorem 4.11 proof, footnote 2, p. 81, <https://theory.cs.princeton.edu/complexity/book.pdf>.
It reuses one assignment and saved result per active variable rather than copying the matrix. -/
@[no_expose] def run (p : List Bool) (code : List (Fin p.length ⊕ Fin 4)) (clock : ℕ) :
    Option Bool :=
  match (machine p code)^[clock] (.enter []) with
  | .ret [] b => some b
  | _ => none

/-- **Correct verdict at the depth-first traversal clock.**
For a prefix of length $n$ and any propositional matrix on those variables, after $4\,2^n-3$
traversal ticks the evaluator has returned the quantified truth value. A postfix leaf evaluation
is one traversal tick regardless of its length. No short-circuit pruning is used.

Source: Arora–Barak, joint 8 January 2007 web draft, §4.3, Theorem 4.11 membership proof and
footnote 2, p. 81, <https://theory.cs.princeton.edu/complexity/book.pdf>. The tick formula is
proved for the explicit traversal here; the draft asserts the workspace order, not this clock. -/
theorem run_correct (p : List Bool) (f : Proposition (Fin p.length)) :
    run p (emit f) (4 * 2 ^ p.length - 3) = some (truth p f) := by
  have clock := tick_count p.length
  have eq : matrix (emit f) = fun s => val (lookup (s.map Option.isSome)) f := funext (leaf_ok f)
  simp only [run,machine,truth,show 4*2^p.length-3 = ticks p.length by omega,eq]
  rw [returns p (fun r => val (lookup r) f) [] p.length (by simp)]; rfl

/-- **Workspace of the evaluator at arbitrary traversal and matrix positions.**
For a prefix $p$, postfix code and numbers $t,j$: twice the number of frames of the evaluator
after $t$ traversal ticks from the empty start, plus the length of the operand stack after the
first $j$ postfix tokens are evaluated, from an empty stack, under the assignment those frames
encode (a variable is true when its frame exists and is a right frame).

Source: Arora–Barak, joint 8 January 2007 web draft, §4.3, Theorem 4.11 proof, p. 81, footnote 2,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text distinguishes quadratic-style
copying from linear shared workspace. The two-bit frame count and the postfix stack measure
are defined here. -/
@[no_expose] def usage (p : List Bool) (code : List (Fin p.length ⊕ Fin 4)) (t j : ℕ) : ℕ :=
  let s := stack ((machine p code)^[t] (.enter []))
  2*s.length + ((code.take j).foldl (opStep fun i => (s[i.val]?.join).isSome) []).length

/-- **Linear bound on both live stacks throughout evaluation.**
For every quantifier prefix, token matrix, traversal clock and matrix-prefix length, the measured
frame and matrix stack payload is at most twice the quantifier count plus the token count.
Even malformed postfix code obeys the space bound; truth correctness is for well-formed matrices.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.3, proof of Theorem 4.11, footnote 2, p. 81,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text gives linear workspace by sharing a partial assignment across calls. The two-stack
payload bound for this particular depth-first machine is proved here. -/
theorem usage_le (p : List Bool) (code : List (Fin p.length ⊕ Fin 4)) (t j : ℕ) :
    usage p code t j ≤ 2*p.length + code.length := by
  have invariant (c : Control) (h : (stack c).length ≤ p.length) :
      (stack (machine p code c)).length ≤ p.length := by
    cases c with
    | enter s => by_cases e : s.length < p.length
                 · simp [stack,machine,tick,e]; omega
                 · simpa only [stack,machine,tick,e,ite_false] using h
    | ret s b => cases s with
      | nil => simp [stack,machine,tick]
      | cons a s => cases a <;> simp_all [stack,machine,tick]; omega
  have bh (d : ℕ) : (stack ((machine p code)^[d] (.enter []))).length ≤ p.length := by
    induction d with
    | zero => simp [stack]
    | succ d ih => rw [Function.iterate_succ_apply']; exact invariant _ ih
  have m := op_bound (fun i : Fin p.length =>
    ((stack ((machine p code)^[t] (.enter [])))[i.val]?.join).isSome) (code.take j) []
  simp only [List.length_nil,Nat.zero_add,List.length_take] at m
  dsimp only [usage]; have := bh t; omega

private def field : Option Bool → ℕ | none => 1 | some false => 2 | some true => 3
private def packFrames : Frames → ℕ | [] => 0 | f::s => 4 * packFrames s + field f
private theorem frame_bound (s : Frames) : packFrames s < 4^s.length := by
  induction s with
  | nil => decide
  | cons f s ih => simp only [packFrames,List.length_cons,pow_succ]
                   have lt : field f < 4 := by rcases f with _ | (_ | _) <;> decide
                   omega
private theorem frame_inj : Function.Injective packFrames := by
  intro s; induction s with
  | nil => intro t h; cases t with
           | nil => rfl
           | cons f t => rcases f with _ | (_ | _) <;> simp [packFrames,field] at h
  | cons f s ih =>
    intro t h; cases t with
    | nil => rcases f with _ | (_ | _) <;> simp [packFrames,field] at h
    | cons g t =>
      simp only [packFrames] at h
      have eq : f = g := by rcases f with _ | (_ | _) <;> rcases g with _ | (_ | _) <;>
                              simp [field] at * <;> omega
      subst g; exact congrArg (_ :: ·) (ih (by omega))
private def packStack : List Bool → ℕ | [] => 1 | b::s => 2 * packStack s + b.toNat
private theorem bits_range (s : List Bool) : 0 < packStack s ∧ packStack s < 2^(s.length+1) := by
  induction s with
  | nil => decide
  | cons b s ih => simp only [packStack,List.length_cons,pow_succ 2 (s.length+1)]
                   cases b <;> simp <;> omega
private theorem bits_inj : Function.Injective packStack := by
  intro s; induction s with
  | nil => intro t h; cases t with
           | nil => rfl
           | cons b t => have := (bits_range t).1; cases b <;> simp [packStack] at h <;> omega
  | cons b s ih =>
    intro t h; cases t with
    | nil => have := (bits_range s).1; cases b <;> simp [packStack] at h <;> omega
    | cons c t =>
      simp only [packStack] at h
      have eq : b = c := by cases b <;> cases c <;> simp_all <;> omega
      subst c; exact congrArg (_ :: ·) (ih (by omega))

/-- **Lossless fixed-width storage for the two evaluator stacks.**
For capacities $n,m$, any list of at most $n$ three-way frames and any stack of at most $m$
Boolean operands can be encoded jointly, by one injective map, into a pair of a $2n$-bit and an
$(m+1)$-bit number. Since the map is injective, both stack lengths can be recovered from the
pair.

Source: Arora and Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 draft,
§4.3, proof of Theorem 4.11, footnote 2, p. 81,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
The text gives linear workspace by sharing a partial assignment across calls. The lossless
fixed-width encoding for the two stacks, including their lengths, is proved here. -/
theorem workspace_encoding (n m : ℕ) : ∃ enc :
    {s : List (Option Bool) // s.length ≤ n} × {v : List Bool // v.length ≤ m} →
      Fin (2 ^ (2 * n)) × Fin (2 ^ (m + 1)), Function.Injective enc := by
  have h (s : List (Option Bool)) (hs : s.length ≤ n) : packFrames s < 2^(2*n) := by
    rw [pow_mul]; exact (frame_bound s).trans_le (Nat.pow_le_pow_right (by decide) hs)
  refine ⟨fun (s,v) => (⟨_,h s.val s.property⟩,⟨_,(bits_range v.val).2.trans_le
    (Nat.pow_le_pow_right (by decide) (by have := v.property; omega))⟩),?_⟩
  rintro ⟨s,v⟩ ⟨t,w⟩ eq; apply Prod.ext
  · exact Subtype.ext (frame_inj (congrArg (fun p => p.1.val) eq))
  · exact Subtype.ext (bits_inj (congrArg (fun p => p.2.val) eq))

end Cslib.Complexity.QuantifierWorkspace
