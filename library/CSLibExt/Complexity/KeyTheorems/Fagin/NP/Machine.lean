/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.Fagin.NP.Logic
public import MathlibExt.Computability.TuringMachine.BitOps

/-!
# A multi-stack machine evaluating a fixed first-order formula

The `NP` verifier for an existential second-order sentence `(k, φ)` evaluates `φ` in the input
graph `(m, t)`, with the relations read off the certificate table `w`. This file builds the
evaluator as a `TM2` program over Boolean stacks and proves it correct and polynomially bounded.

* Stacks (`K D`): the graph size `m` in unary on `N`, the edge table `t` on `T` (bit `0` on
  top), the relation table `w` on `W`, one unary counter `V i` per quantifier level `i < D`, the
  always empty stack `Z` (the value `0`, for free variables), and scratch stacks.
* The program is compiled from the formula in continuation-passing style (`cprog`): the code of a
  subformula has its own labels (`FL ψ`, built along `ψ`) and two exit labels, one taken when the
  subformula holds and one when it fails. At quantifier depth `ℓ`, de Bruijn variable `j` is the
  counter `V (ℓ - 1 - j)` if `j < ℓ` and `Z` otherwise (`vs`).
* Atoms: `x_a = x_b` compares two counters (`cmp_run`); `∃ φ` loops the counter of its level over
  `0, …, m - 1`; a relation atom computes the table position of its entry in unary by Horner's
  rule (`mul_run`, `copy_run`) and reads that bit of `T` (edges) or `W` (the quantified relations),
  restoring the table.
* `eval_run`: for code with enough levels and a large enough arity bound (`ℓ + qdepth ψ ≤ D`,
  `maxArity ψ ≤ A`), from the entry label of `ψ` the program reaches the exit label of `ψ`'s truth
  value within `(bndP A k ψ).eval m` steps, with every stack restored. Without enough levels, a
  quantifier beyond level `D` takes its own false exit; with too small a bound, so does a relation
  atom other than the edge relation with arity above `A` (the edge relation on two variables is
  read whatever `A` is).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP

open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.Complexity.KeyTheorems.Fagin

/-! ### Stacks and labels -/

/-- **Stacks of the Fagin verifier.** For a number $D$ of quantifier levels: the input $X$, the
certificate $W$, the counters and scratch stacks of the front end ($N$ holding the number $m$ of
vertices, $C$, $E$, $T_0$, $L_c$, $N_2$, $Q_0$, $A_0$, $B_0$, $F_1, \dots, F_4$), the edge table
$T$, the always empty stack $Z$, the scratch stacks $T_A$, $T_B$, $P$, $Q$, $A_D$, $T_T$, $H$ of
the evaluator, and one counter $V_i$ for each quantifier level $i < D$. -/
inductive K (D : ℕ)
  | X | W | N | C | E | T0 | T | Lc | N2 | Q0 | A0 | B0 | F1 | F2 | F3 | F4
  | Z | TA | TB | P | Q | AD | TT | H
  | V (i : Fin D)
  deriving DecidableEq

-- Statements of the Fagin verifier. Statements of a `TM2` machine whose stacks are `K D`, each
-- over the alphabet `Bool`, with labels `L` and one Boolean of internal state.
abbrev Stmt (D : ℕ) (L : Type) := TM2.Stmt (fun _ : K D => Bool) L Bool

-- Stack contents of the Fagin verifier.
abbrev Stk (D : ℕ) := ∀ _ : K D, List Bool

/-- **Stack of a de Bruijn variable.** At quantifier depth $\ell \le D$, variable $j$ is held on
the counter $V_{\ell - 1 - j}$ when $j < \ell$; every other variable is free and denotes vertex
$0$, held on the always empty stack $Z$. -/
def vs (D ℓ j : ℕ) : K D :=
  if h : j < ℓ ∧ ℓ ≤ D then .V ⟨ℓ - 1 - j, by omega⟩ else .Z

/-- **Variable stacks.** A stack is a variable stack when it is $Z$ or one of the counters
$V_i$. -/
def IsVar {D : ℕ} (s : K D) : Prop := s = .Z ∨ ∃ i, s = .V i

theorem vs_isVar (D ℓ j : ℕ) : IsVar (vs D ℓ j) := by
  unfold vs IsVar; split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

section IsVar

variable {D : ℕ} {s : K D} (hs : IsVar s)
include hs

theorem IsVar.ne_TA : s ≠ .TA := by rcases hs with rfl | ⟨i, rfl⟩ <;> simp
theorem IsVar.ne_TB : s ≠ .TB := by rcases hs with rfl | ⟨i, rfl⟩ <;> simp
theorem IsVar.ne_P : s ≠ .P := by rcases hs with rfl | ⟨i, rfl⟩ <;> simp
theorem IsVar.ne_Q : s ≠ .Q := by rcases hs with rfl | ⟨i, rfl⟩ <;> simp
theorem IsVar.ne_TT : s ≠ .TT := by rcases hs with rfl | ⟨i, rfl⟩ <;> simp

end IsVar

-- Labels of an equation atom: the comparison loop and its two restoring transfers.
inductive EqL | go | rA (o : Ordering) | rB (o : Ordering)
  deriving DecidableEq, Fintype

-- Labels of one Horner step: multiply the accumulator by $m$, add one digit, move back.
inductive HPh | head | body | l2 | rest | drain | cp1 | cp2 | mv
  deriving DecidableEq

-- `HPh` is finite.
instance HPh.instFintypeEnumFix : Fintype HPh where
  elems := ⟨↑[HPh.head, .body, .l2, .rest, .drain, .cp1, .cp2, .mv], by decide⟩
  complete := fun x => by cases x <;> decide

-- Labels of a table lookup: walk to the position, read the bit, restore the table.
inductive LkL | walk | read | back (b : Bool)
  deriving DecidableEq, Fintype

-- Labels of a relation atom with at most $R$ digits.
inductive RelL (R : ℕ) | init | step (i : Fin R) (p : HPh) | look (l : LkL)
  deriving DecidableEq, Fintype

-- Labels of an existential quantifier loop.
inductive ExL | chk | rA (o : Ordering) | rB (o : Ordering) | inc | dT | dF
  deriving DecidableEq, Fintype

/-- **Labels of the code of a formula.** The labels of the code of $\psi$, one family per
subformula occurrence, for relation atoms with at most $R$ digits. -/
def FL (R : ℕ) : FaginFO → Type
  | .eq _ _ => EqL
  | .rel _ _ => RelL R
  | .not φ => FL R φ
  | .and φ ψ => FL R φ ⊕ FL R ψ
  | .or φ ψ => FL R φ ⊕ FL R ψ
  | .exists φ => ExL ⊕ FL R φ

-- The labels of the code of a formula are finite.
@[instance_reducible] def FL.fintype (R : ℕ) : (ψ : FaginFO) → Fintype (FL R ψ)
  | .eq _ _ => inferInstanceAs (Fintype EqL)
  | .rel _ _ => inferInstanceAs (Fintype (RelL R))
  | .not φ => FL.fintype R φ
  | .and φ ψ => letI := FL.fintype R φ; letI := FL.fintype R ψ
      inferInstanceAs (Fintype (FL R φ ⊕ FL R ψ))
  | .or φ ψ => letI := FL.fintype R φ; letI := FL.fintype R ψ
      inferInstanceAs (Fintype (FL R φ ⊕ FL R ψ))
  | .exists φ => letI := FL.fintype R φ; inferInstanceAs (Fintype (ExL ⊕ FL R φ))

-- The labels of the code of a formula have decidable equality.
@[instance_reducible] def FL.decEq (R : ℕ) : (ψ : FaginFO) → DecidableEq (FL R ψ)
  | .eq _ _ => inferInstanceAs (DecidableEq EqL)
  | .rel _ _ => inferInstanceAs (DecidableEq (RelL R))
  | .not φ => FL.decEq R φ
  | .and φ ψ => letI := FL.decEq R φ; letI := FL.decEq R ψ
      inferInstanceAs (DecidableEq (FL R φ ⊕ FL R ψ))
  | .or φ ψ => letI := FL.decEq R φ; letI := FL.decEq R ψ
      inferInstanceAs (DecidableEq (FL R φ ⊕ FL R ψ))
  | .exists φ => letI := FL.decEq R φ; inferInstanceAs (DecidableEq (ExL ⊕ FL R φ))

instance (R : ℕ) (ψ : FaginFO) : Fintype (FL R ψ) := FL.fintype R ψ
instance (R : ℕ) (ψ : FaginFO) : DecidableEq (FL R ψ) := FL.decEq R ψ

-- Entry label of the code of a formula.
def entry (R : ℕ) : (ψ : FaginFO) → FL R ψ
  | .eq _ _ => (EqL.go : EqL)
  | .rel _ _ => (RelL.init : RelL R)
  | .not φ => entry R φ
  | .and φ _ => (Sum.inl (entry R φ) : FL R φ ⊕ _)
  | .or φ _ => (Sum.inl (entry R φ) : FL R φ ⊕ _)
  | .exists φ => (Sum.inl ExL.chk : ExL ⊕ FL R φ)

/-! ### The code -/

section Code

variable {D : ℕ} {L : Type}

/-- **Code of an equation atom.** Compare the counters $s_a$ and $s_b$ (restoring both) and go
to $T$ if they are equal and to $F$ otherwise; if they are the same stack, go to $T$ at once. -/
def eqProg (sa sb : K D) (ι : EqL → L) (Tl Fl : L) : EqL → Stmt D L
  | .go => if sa = sb then .goto fun _ => Tl else
      cmpStep sa sb .TA .TB true true (ι .go) (ι (.rA .lt)) (ι (.rA .eq)) (ι (.rA .gt))
  | .rA o => xfer .TA [⟨sa, true⟩] (ι (.rA o)) (ι (.rB o))
  | .rB o => xfer .TB [⟨sb, true⟩] (ι (.rB o)) (if o = .eq then Tl else Fl)

/-- **Code of one Horner step.** With the accumulator $p$ on $P$ and a digit counter $d$:
$Q := p \cdot m$ (from $N$), drain $P$, $Q := Q + d$, and move $Q$ back onto $P$; then go to
$\mathit{next}$. -/
def stepProg (d : K D) (here : HPh → L) (next : L) : HPh → Stmt D L
  | .head => forHead .P .AD true (here .body) (here .rest)
  | .body => xfer .N [⟨.Q, true⟩, ⟨.TT, true⟩] (here .body) (here .l2)
  | .l2 => xfer .TT [⟨.N, true⟩] (here .l2) (here .head)
  | .rest => xfer .AD [⟨.P, true⟩] (here .rest) (here .drain)
  | .drain => xfer .P [] (here .drain) (here .cp1)
  | .cp1 => xfer d [⟨.Q, true⟩, ⟨.TT, true⟩] (here .cp1) (here .cp2)
  | .cp2 => xfer .TT [⟨d, true⟩] (here .cp2) (here .mv)
  | .mv => xfer .Q [⟨.P, true⟩] (here .mv) next

/-- **Code of a table lookup.** Pop the position counter $P$, moving one bit of the table $S_x$
(if any is left) onto $H$ per unit; read the bit on top of $S_x$ (false if $S_x$ is exhausted);
move $H$ back onto $S_x$ and go to $T$ if the bit is true and to $F$ otherwise. -/
def lookProg (Sx : K D) (here : LkL → L) (Tl Fl : L) : LkL → Stmt D L
  | .walk => .pop .P (fun _ o => o.isSome) <| .branch id
      (.peek Sx (fun _ o => o.isSome) <| .branch id
        (.pop Sx (fun _ o => o.getD false) <| .push .H id <| .goto fun _ => here .walk)
        (.goto fun _ => here .walk))
      (.goto fun _ => here .read)
  | .read => .peek Sx (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => here (.back true)) (.goto fun _ => here (.back false))
  | .back b => moveB .H Sx some id (here (.back b)) (if b then Tl else Fl)

/-- **Next Horner label.** The label of Horner step $j$ of an atom with $n$ digits when $j < n$ and
$j < R$, and the start of the lookup otherwise; so every digit gets a step only when $n \le R$. -/
def stepEntry (R n j : ℕ) : RelL R :=
  if h : j < n ∧ j < R then .step ⟨j, h.2⟩ .head else .look .walk

/-- **Code of a relation atom.** For atom data $(S_x, c, ds)$ (a table stack, a leading number
and digit stacks): put $c$ on $P$, run one Horner step for each of the first $R$ digits, and look
up the resulting position in $S_x$; it reads the intended position when there are at most $R$
digits. Without data, go to $F$. -/
def relProg (R : ℕ) (ι : RelL R → L) (Tl Fl : L) :
    Option (K D × ℕ × List (K D)) → RelL R → Stmt D L
  | none => fun _ => .goto fun _ => Fl
  | some (Sx, c, ds) => fun
    | .init => emit .P (List.replicate c true) (ι (stepEntry R ds.length 0))
    | .step i p => stepProg (ds.getD i.val .Z) (fun p => ι (.step i p))
        (ι (stepEntry R ds.length (i.val + 1))) p
    | .look l => lookProg Sx (fun l => ι (.look l)) Tl Fl l

-- Data of a relation atom. For relation symbol $i$ applied to variables $a_1, \dots, a_r$ at
-- depth $\ell$: the edge relation ($i = 0$, $r = 2$) reads the table $T$ at the number with digits
-- $a_1, a_2$ in base $m$; relation $i - 1 < k$ with $r \le A$ reads $W$ at its table position
-- (`tablePos`). The edge relation on two variables is not subject to the bound A. Otherwise there
-- is no data and the atom's code goes to its own false exit: this is correct for the edge symbol
-- on lists of length other than 2 and for symbols above k, which are false, but not for a relation
-- atom other than the edge relation with arity above A, which the code then evaluates as false.
def atomData (D A k ℓ i : ℕ) (args : List ℕ) : Option (K D × ℕ × List (K D)) :=
  if i = 0 then
    if args.length = 2 then some (.T, 0, args.map (vs D ℓ)) else none
  else if i - 1 < k ∧ args.length ≤ A then
    some (.W, tableCode A (i - 1) args.length,
      List.replicate (A - args.length) .Z ++ args.map (vs D ℓ))
  else none

/-- **Code of an existential quantifier at depth $\ell$.** Loop the counter $V_\ell$ from $0$:
while it is below $m$ (on $N$), run the body (at $\mathit{body}$), which returns to $d_T$ when it
holds and to $\mathit{inc}$ when it fails; $\mathit{inc}$ increments the counter; $d_T$ and $d_F$
drain the counter and go to $T$ and $F$. If $\ell \ge D$ there is no counter and the code goes to
$F$ at once. -/
def exProg (D ℓ : ℕ) (ι : ExL → L) (body Tl Fl : L) : ExL → Stmt D L :=
  if h : ℓ < D then fun
    | .chk => cmpStep (.V ⟨ℓ, h⟩) .N .TA .TB true true (ι .chk) (ι (.rA .lt)) (ι (.rA .eq))
        (ι (.rA .gt))
    | .rA o => xfer .TA [⟨.V ⟨ℓ, h⟩, true⟩] (ι (.rA o)) (ι (.rB o))
    | .rB o => xfer .TB [⟨.N, true⟩] (ι (.rB o)) (if o = .lt then body else ι .dF)
    | .inc => incr (.V ⟨ℓ, h⟩) true (ι .chk)
    | .dT => xfer (.V ⟨ℓ, h⟩) [] (ι .dT) Tl
    | .dF => xfer (.V ⟨ℓ, h⟩) [] (ι .dF) Fl
  else fun _ => .goto fun _ => Fl

end Code

/-- **Code of a formula.** For $D$ quantifier levels, a length bound $A$ for relation entries and
$k$ relations, the code of $\psi$ at depth $\ell$, with its labels embedded by $\iota$ into the
label type $L$ and exit labels $T$ and $F$. When $\ell$ plus the quantifier depth of $\psi$ is at
most $D$ and every relation atom of $\psi$ has arity at most $A$, it takes $T$ exactly when $\psi$
holds. Otherwise a quantifier beyond level $D$, and a relation atom other than the edge relation
with arity above $A$, take their own false exits; the edge relation on two variables is read from
the edge table whatever $A$ is. -/
def cprog (D A k : ℕ) : (ψ : FaginFO) → (ℓ : ℕ) → {L : Type} → (FL (A + 2) ψ → L) → L → L →
    FL (A + 2) ψ → Stmt D L
  | .eq a b, ℓ, _, ι, Tl, Fl => eqProg (vs D ℓ a) (vs D ℓ b) ι Tl Fl
  | .rel i args, ℓ, _, ι, Tl, Fl => relProg (A + 2) ι Tl Fl (atomData D A k ℓ i args)
  | .not φ, ℓ, _, ι, Tl, Fl => cprog D A k φ ℓ ι Fl Tl
  | .and φ ψ, ℓ, _, ι, Tl, Fl => fun
      | .inl l => cprog D A k φ ℓ (ι ∘ Sum.inl) (ι (.inr (entry _ ψ))) Fl l
      | .inr l => cprog D A k ψ ℓ (ι ∘ Sum.inr) Tl Fl l
  | .or φ ψ, ℓ, _, ι, Tl, Fl => fun
      | .inl l => cprog D A k φ ℓ (ι ∘ Sum.inl) Tl (ι (.inr (entry _ ψ))) l
      | .inr l => cprog D A k ψ ℓ (ι ∘ Sum.inr) Tl Fl l
  | .exists φ, ℓ, _, ι, Tl, Fl => fun
      | .inl l => exProg D ℓ (ι ∘ Sum.inl) (ι (.inr (entry _ φ))) Tl Fl l
      | .inr l => cprog D A k φ (ℓ + 1) (ι ∘ Sum.inr) (ι (.inl .dT)) (ι (.inl .inc)) l

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.NP
