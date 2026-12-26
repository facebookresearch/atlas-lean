/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Simulation

/-!
# IF-CIRC and NAND-CIRC

**Gate replacement.** Write $N(a,b)=\neg(a\land b)$. The four NANDs for a conditional compute
$N(N(c,y),N(N(c,c),z))$. In the other direction, $\mathrm{IF}(a,\mathrm{IF}(b,0,1),1)$ computes
$N(a,b)$. CSLib substitutes these small circuits in program order and renames the designated
outputs, so later gates and repeated outputs can use the same computed wire.

**Why a seed wire is needed.** A literal has no arguments, and NAND has no nullary operation.
From an input wire $x$, the circuit can form $t=N(x,N(x,x))=1$, then $N(t,t)=0$. Giving each
literal access to the first input wire therefore suffices without changing the input arity.

Size here counts operation gates, including literals; inputs, fan-out and output selection are
free. The gate bounds below describe these translations, not optimal costs.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Equivalence for positive input arity of
the conditional-and-literals basis and the constant-free binary NAND basis is proved here.
-/

@[expose] public section

namespace Cslib.Circuits.IfCirc

/-- **IF-CIRC operations.** The operation symbols are a conditional and a literal for each of
the two bits $0$ and $1$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The gate vocabulary of a conditional and
literal bits is defined here. -/
inductive Op where
  /-- **Conditional.** The symbol for $\mathrm{IF}(c,y,z)$. -/
  | select
  /-- **Literal.** The symbol for a fixed bit $b$. -/
  | literal (value : Bool)

/-- **IF-CIRC signature.** The conditional has arity $3$ and the two literals have arity $0$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The ternary conditional and nullary
literal signature is defined here. -/
abbrev signature : Signature where
  Op := Op
  Arity
    | .select => 3
    | .literal _ => 0

/-- **IF-CIRC evaluation.** The literal $b$ returns $b$, and $\mathrm{IF}(c,y,z)$ returns $y$
when $c=1$ and $z$ when $c=0$.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
The Boolean interpretation of the
conditional and literal gates is defined here. -/
def interpretation : Interpretation signature Bool
  | .select, x => bif x 0 then x 1 else x 2
  | .literal b, _ => b

local notation "Nand" => (Signature.mk Unit (fun _ => 2))
local notation "evalNand" => ((fun _ x => !(x 0 && x 1)) : Interpretation Nand Bool)

variable {n m g : ℕ}

-- Lift the native program substitution to a circuit by renaming its designated outputs.
private def replaceGates {σ τ : Signature} (c : Circuit σ n m)
    (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1) : Circuit τ n m :=
  ⟨c.program.simulateProgram impl, c.program.simulateRenaming impl ∘ c.outputs⟩

private theorem eval_replaceGates {σ τ : Signature} {I : Interpretation σ Bool}
    {J : Interpretation τ Bool} (c : Circuit σ n m) (impl : ∀ op : σ.Op, Circuit τ (σ.Arity op) 1)
    (h : ∀ op, (impl op).Computes J (single (I op))) : (replaceGates c impl).eval J = c.eval I :=
  funext fun x => congrArg (· ∘ c.outputs) (c.program.trace_simulate impl h x)

private def selectLine (c y z : Wire n g) : Line signature n g :=
  ⟨.select, fun i => if i = 0 then c else if i = 1 then y else z⟩

-- With both literals available, IF(y, 0, 1) negates y and IF(x, ¬y, 1) is NAND(x,y).
private def nandGadget : Circuit signature 2 1 :=
  let zero : Program signature 2 1 := .gate .empty ⟨.literal false, Fin.elim0⟩
  let one := zero.gate ⟨.literal true, Fin.elim0⟩
  let neg := one.gate (selectLine (.input 1) (.gate 0) (.gate 1))
  ⟨neg.gate (selectLine (.input 0) (.gate 2) (.gate 1)), fun _ => .gate 3⟩

/-- **NAND to IF-CIRC.** Replace each NAND gate by $2$ literals and $2$ conditional gates,
retaining the input and output arities. -/
@[no_expose] def ofNand (c : Circuit Nand n m) : Circuit signature n m :=
  replaceGates c fun _ => nandGadget

/-- **Correctness of NAND replacement.** All $m$ outputs of the IF-CIRC translation agree with
the original NAND circuit on every tuple of $n$ input bits. -/
theorem eval_ofNand (c : Circuit Nand n m) : (ofNand c).eval interpretation = c.eval evalNand := by
  apply eval_replaceGates
  intro _ x
  funext j
  change (bif x 0 then (bif x 1 then false else true) else true) = !(x 0 && x 1)
  cases x 0 <;> cases x 1 <;> rfl

/-- **Size of NAND replacement.** A circuit with $s$ NAND gates translates to exactly $4s$
IF-CIRC gates, counting literals. -/
theorem size_ofNand (c : Circuit Nand n m) : (ofNand c).size = 4 * c.size :=
  c.program.cost_const 4

-- Make the seed an ordinary argument of each literal so that native gate substitution applies.
private abbrev seeded : Signature where
  Op := Op
  Arity
    | .select => 3
    | .literal _ => 1

private def seededEval (op : Op) : (Fin (seeded.Arity op) → Bool) → Bool :=
  match op with
  | .select => fun x => bif x 0 then x 1 else x 2
  | .literal b => fun _ => b

private def seedLine (i : Fin n) : Line signature n g → Line seeded n g
  | ⟨.select, w⟩ => ⟨.select, w⟩
  | ⟨.literal b, _⟩ => ⟨.literal b, fun _ => .input i⟩

private def seedProgram (i : Fin n) : {g : ℕ} → Program signature n g → Program seeded n g
  | _, .empty => .empty
  | _, .gate p l => (seedProgram i p).gate (seedLine i l)

private theorem eval_seedProgram (i : Fin n) (p : Program signature n g) (x : Fin n → Bool) :
    (seedProgram i p).eval seededEval x = p.eval interpretation x := by
  induction p with
  | empty => rfl
  | gate p l ih =>
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [seedProgram, Program.eval_gate_last, ih]
      rcases l with ⟨op, w⟩
      cases op <;> rfl
    · simp only [seedProgram, Program.eval_gate_castSucc, ih]

private def nandLine (a b : Wire n g) : Line Nand n g :=
  ⟨(), fun i => if i = 0 then a else b⟩

private def ifGadget : (op : Op) → Circuit Nand (seeded.Arity op) 1
  | .select =>
    let neg : Program Nand 3 1 := .gate .empty (nandLine (.input 0) (.input 0))
    let yes := neg.gate (nandLine (.input 0) (.input 1))
    let no := yes.gate (nandLine (.gate 0) (.input 2))
    ⟨no.gate (nandLine (.gate 1) (.gate 2)), fun _ => .gate 3⟩
  | .literal b =>
    let neg : Program Nand 1 1 := .gate .empty (nandLine (.input 0) (.input 0))
    let one := neg.gate (nandLine (.input 0) (.gate 0))
    if b then ⟨one, fun _ => .gate 1⟩
    else ⟨one.gate (nandLine (.gate 1) (.gate 1)), fun _ => .gate 2⟩

private theorem ifGadget_correct (op : Op) :
    (ifGadget op).Computes evalNand (single (seededEval op)) := by
  intro x
  funext j
  cases op with
  | select =>
    change (!(!(x 0 && x 1) && !(!(x 0 && x 0) && x 2))) = (bif x 0 then x 1 else x 2)
    cases x 0 <;> simp
  | literal b =>
    cases b
    · change (!(!(x 0 && !(x 0 && x 0)) && !(x 0 && !(x 0 && x 0)))) = false
      cases x 0 <;> rfl
    · change (!(x 0 && !(x 0 && x 0))) = true
      cases x 0 <;> rfl

/-- **IF-CIRC to NAND.** For $n>0$, replace conditionals by NAND selectors and synthesize each
literal from the first input wire, keeping all $m$ designated outputs. -/
@[no_expose] def toNand (hn : 0 < n) (c : Circuit signature n m) : Circuit Nand n m :=
  replaceGates (⟨seedProgram ⟨0, hn⟩ c.program, c.outputs⟩ : Circuit seeded n m) ifGadget

/-- **Correctness of conditional and literal replacement.** For $n>0$, all $m$ translated NAND
outputs agree with the IF-CIRC outputs on every tuple of $n$ input bits. -/
theorem eval_toNand (hn : 0 < n) (c : Circuit signature n m) :
    (toNand hn c).eval evalNand = c.eval interpretation := by
  unfold toNand
  rw [eval_replaceGates _ _ ifGadget_correct]
  funext x j
  simp only [Circuit.eval, Function.comp_apply, Program.trace, eval_seedProgram]

/-- **Size of conditional and literal replacement.** For $n>0$, an IF-CIRC circuit with $s$
gates translates to at most $4s$ NAND gates. -/
theorem size_toNand_le (hn : 0 < n) (c : Circuit signature n m) :
    (toNand hn c).size ≤ 4 * c.size := by
  let p := seedProgram ⟨0, hn⟩ c.program
  change p.cost (fun op => (ifGadget op).size) ≤ 4 * c.size
  rw [← p.cost_const 4]
  apply p.cost_mono
  rintro (_ | b)
  · exact le_rfl
  · cases b <;> decide

/-- **Equivalence of IF-CIRC and NAND-CIRC.** For $n>0$ and any $m$, a Boolean map from $n$
input bits to $m$ output bits is computed by an IF-CIRC circuit if and only if it is computed by
a circuit over binary NAND alone.

Source: B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
<https://files.boazbarak.org/introtcs/lnotes_book.pdf> (not read; unverified).
Equivalence of the two bases on positive
input arities, with the displayed input and output conventions, is proved here. -/
theorem computes_iff_nand (hn : 0 < n) (f : (Fin n → Bool) → Fin m → Bool) :
    (∃ c : Circuit signature n m, c.Computes interpretation f) ↔
      ∃ d : Circuit Nand n m, d.Computes evalNand f := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨toNand hn c, fun x => (congrFun (eval_toNand hn c) x).trans (hc x)⟩
  · rintro ⟨d, hd⟩
    exact ⟨ofNand d, fun x => (congrFun (eval_ofNand d) x).trans (hd x)⟩

/-- **NAND with no inputs.** For $m>0$ there is no $0$-input, $m$-output circuit over binary
NAND without constants. -/
theorem isEmpty_nand_zero_input (hm : 0 < m) : IsEmpty (Circuit Nand 0 m) :=
  -- Interpret each binary symbol as first projection on the empty type. Any output would
  -- then produce an element of that type from the unique empty input tuple.
  ⟨fun c => Fin.elim0 (c.eval (fun _ args => args 0) (id : Fin 0 → Fin 0) ⟨0, hm⟩)⟩

end Cslib.Circuits.IfCirc
