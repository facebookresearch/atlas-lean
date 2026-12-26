/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Complexity
public import MathlibExt.Order.BooleanFunction.SelfDual
import Cslib.Computability.Circuit.Boolean.Complexity
import Cslib.Computability.Circuit.Simulation

/-!
# Majority, negation and the effect of a constant

**Complement symmetry.** Ternary majority and negation both commute with simultaneous bit
complementation. Adding the literal $1$ breaks this symmetry: it also supplies $0$ via negation,
and a majority gate with third argument $0$ or $1$ computes AND or OR, respectively.

**Recovering the constant-free functions.** For any self-dual target on a nonempty input tuple,
pick one input $t$. In a circuit for the target, replace every literal $1$ by $\neg t$. This is
correct on the slice $t=0$. The translated circuit and the target are both self-dual, so their
values on the complementary slice must agree as well. No monotonicity assumption is needed.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The exact expressive power with and without
a constant is proved here.
-/

@[expose] public section

namespace Cslib.Circuits.MajorityNot

open MetaMathlibExt

/-- **Constant-free gate symbols.** There are two operations: negation and ternary majority.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The two-symbol gate vocabulary is defined
here. -/
inductive Op where
  /-- **Inverter.** The symbol for $\neg$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The inverter symbol in this vocabulary is
defined here. -/
  | neg
  /-- **Three-way vote.** The symbol for $\mathrm{MAJ}_3$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The ternary majority symbol in this
vocabulary is defined here. -/
  | maj

/-- **Majority-negation signature.** An inverter has one argument; a vote has three. Neither
symbol can be used as a literal.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The constant-free signature with these
arities is defined here. -/
abbrev signature : Signature where
  Op := Op
  Arity | .neg => 1 | .maj => 3

/-- **Gate evaluation.** Negation flips its input bit; the vote returns $1$ precisely when at
least two of the three supplied bits are $1$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The interpretation of this two-symbol
vocabulary is defined here. -/
def interpretation : Interpretation signature Bool
  | .neg, x => !x 0
  | .maj, x => Bool.atLeastTwo (x 0) (x 1) (x 2)

/-- **Signature with a high bit.** Keep each majority-negation symbol and add a nullary symbol
for $1$, represented by `none`.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The extension by a nullary true symbol is
defined here. -/
abbrev withOne : Signature where
  Op := Option Op
  Arity | none => 0 | some op => signature.Arity op

/-- **Evaluation with a high bit.** The new symbol evaluates to $1$. Neither negation nor
majority changes its interpretation.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The Boolean interpretation of the extended
vocabulary is defined here. -/
def withOneInterpretation : Interpretation withOne Bool
  | none, _ => true
  | some op, x => interpretation op x

variable {n m g : ℕ}

private def flip : Homomorphism interpretation interpretation where
  map := Bool.not
  homomorphic := by
    intro op x
    cases op with
    | neg => rfl
    | maj =>
      change (!(Bool.atLeastTwo (x 0) (x 1) (x 2))) = Bool.atLeastTwo (!(x 0)) (!(x 1)) (!(x 2))
      cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

/-- **Each output is self-dual.** In a circuit without literals, the Boolean function carried
by any selected output equals its dual $f^\star(x)=\neg f(\bar x)$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Self-duality of each output in the absence
of literals is proved here. -/
theorem eval_eq_dual (c : Circuit signature n m) (j : Fin m) :
    (fun x => c.eval interpretation x j) =
      booleanFunctionDual n (fun x => c.eval interpretation x j) := by
  funext x
  have h := congrFun (c.map_eval flip x) j
  change (!(c.eval interpretation x j)) = c.eval interpretation (booleanVectorComplement n x) j at h
  simp only [booleanFunctionDual_apply, ← h, Bool.not_not]

/-- **A constant bit is unreachable.** At any input arity $n$, no constant-free circuit can
have its single output fixed to a prescribed bit $b$ on all assignments.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Impossibility of a constant output in the
constant-free basis is proved here. -/
theorem not_computes_const (n : ℕ) (b : Bool) :
    ¬ ∃ c : Circuit signature n 1, c.Computes interpretation (fun _ _ => b) := by
  rintro ⟨c, hc⟩
  have h := congrFun (eval_eq_dual c 0) (fun _ => false)
  simp only [booleanFunctionDual_apply, funext hc] at h
  cases b <;> contradiction

private def high : Line withOne n g := ⟨none, Fin.elim0⟩

private def invert (a : Wire n g) : Line withOne n g := ⟨some .neg, fun _ => a⟩

private def vote (a b c : Wire n g) : Line withOne n g :=
  ⟨some .maj, fun i => if i = 0 then a else if i = 1 then b else c⟩

private theorem simulates_deMorgan : withOneInterpretation.Simulates Boolean.interpretation := by
  apply Interpretation.simulates_iff.mpr
  intro op
  cases op with
  | const b =>
    let one : Program withOne 0 1 := .gate .empty high
    cases b with
    | true => exact ⟨⟨one, fun _ => .gate 0⟩, fun _ => rfl⟩
    | false => exact ⟨⟨one.gate (invert (.gate 0)), fun _ => .gate 1⟩, fun _ => rfl⟩
  | not => exact ⟨⟨.gate .empty (invert (.input 0)), fun _ => .gate 0⟩, fun _ => rfl⟩
  | and =>
    let one : Program withOne 2 1 := .gate .empty high
    let zero := one.gate (invert (.gate 0))
    refine ⟨⟨zero.gate (vote (.input 0) (.input 1) (.gate 1)), fun _ => .gate 2⟩, ?_⟩
    intro x
    funext j
    change Bool.atLeastTwo (x 0) (x 1) false = (x 0 && x 1)
    cases x 0 <;> cases x 1 <;> rfl
  | or =>
    let one : Program withOne 2 1 := .gate .empty high
    refine ⟨⟨one.gate (vote (.input 0) (.input 1) (.gate 0)), fun _ => .gate 1⟩, ?_⟩
    intro x
    funext j
    change Bool.atLeastTwo (x 0) (x 1) true = (x 0 || x 1)
    cases x 0 <;> cases x 1 <;> rfl

/-- **One literal suffices for universality.** With $1$ as a nullary gate, majority and negation
can realize any map $\{0,1\}^n\to\{0,1\}^m$, including constant tuples at $n=0$.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Universality after adding a single true
literal is proved here. -/
theorem exists_computes_withOne (f : (Fin n → Bool) → Fin m → Bool) :
    ∃ c : Circuit withOne n m, c.Computes withOneInterpretation f := by
  let _ : withOneInterpretation.IsComplete := simulates_deMorgan.isComplete
  exact Interpretation.IsComplete.exists_computes f

-- Substitute NOT(t) for the literal 1. Gate indices and all nonliteral operations are unchanged.
private def unpinLine (t : Fin n) : Line withOne n g → Line signature n g
  | ⟨none, _⟩ => ⟨.neg, fun _ => .input t⟩
  | ⟨some op, w⟩ => ⟨op, w⟩

private def unpin (t : Fin n) : {g : ℕ} → Program withOne n g → Program signature n g
  | _, .empty => .empty
  | _, .gate p l => (unpin t p).gate (unpinLine t l)

private theorem eval_unpin (p : Program withOne n g) (t : Fin n) (x : Fin n → Bool)
    (hx : x t = false) : (unpin t p).eval interpretation x = p.eval withOneInterpretation x := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    rw [unpin]
    funext j
    cases j using Fin.lastCases with
    | last =>
      simp only [Program.eval_gate_last]
      rcases l with ⟨_ | op, w⟩
      · change (!(x t)) = true
        simp only [hx, Bool.not_false]
      · exact congrArg (fun v => interpretation op (Wire.elim x v ∘ w)) ih
    | cast k =>
      simp only [Program.eval_gate_castSucc]
      exact congrFun ih k

/-- **Self-duality characterizes the constant-free basis.** An $n$-input Boolean map with $m$
outputs is computable using just majority and negation precisely when each coordinate function
equals its dual. This also covers empty tuples: for $n=0$ only $m=0$ is possible.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The self-duality characterization, including
empty input and output tuples, is proved here. -/
theorem exists_computes_iff_selfDual (f : (Fin n → Bool) → Fin m → Bool) :
    (∃ c : Circuit signature n m, c.Computes interpretation f) ↔
      ∀ j, (fun x => f x j) = booleanFunctionDual n (fun x => f x j) := by
  constructor
  · rintro ⟨c, hc⟩ j
    simpa only [funext hc] using eval_eq_dual c j
  · intro hf
    cases n with
    | zero =>
      cases m with
      | zero => exact ⟨Circuit.id signature 0, fun _ => Subsingleton.elim _ _⟩
      | succ m =>
        let x : Fin 0 → Bool := Fin.elim0
        have h := congrFun (hf 0) x
        change f x 0 = !(f (booleanVectorComplement 0 x) 0) at h
        rw [show booleanVectorComplement 0 x = x from Subsingleton.elim _ _] at h
        cases hb : f x 0 <;> simp [hb] at h
    | succ n =>
      obtain ⟨c, hc⟩ := exists_computes_withOne f
      let d : Circuit signature (n + 1) m := ⟨unpin 0 c.program, c.outputs⟩
      have slice (x : Fin (n + 1) → Bool) (hx : x 0 = false) : d.eval interpretation x = f x := by
        rw [← hc x]
        funext j
        change Wire.elim x ((unpin 0 c.program).eval interpretation x) (c.outputs j) = _
        rw [eval_unpin _ _ _ hx]
        rfl
      refine ⟨d, fun x => ?_⟩
      cases ht : x 0 with
      | false => exact slice x ht
      | true =>
        funext j
        have hd := congrFun (eval_eq_dual d j) x
        have ht' : booleanVectorComplement (n + 1) x 0 = false := by
          simp [booleanVectorComplement, ht]
        simp only [booleanFunctionDual_apply, slice _ ht'] at hd
        exact hd.trans (congrFun (hf j) x).symm

end Cslib.Circuits.MajorityNot
