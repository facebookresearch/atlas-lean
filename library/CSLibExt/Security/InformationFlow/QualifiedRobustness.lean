/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Security.InformationFlow.RobustDeclassification

/-!
# Qualified robustness

Qualified robustness generalizes robust declassification to languages containing an endorsement
construct $\mathrm{endorse}(e, \ell)$ that allows untrusted inputs to influence information
release in designated places. Under the scrambling semantics, an endorsement expression
evaluates nondeterministically to any natural-number value `val`, so each configuration denotes a
set of possible executions rather than a single deterministic trace.

Two trace sets are weakly indistinguishable at observer level $\ell$ when, whenever both contain
at least one terminating trace, every terminating trace of each is high-stutter equivalent at
$\ell$ to some terminating trace of the other. Two configurations are strongly indistinguishable at
$\ell$ when they are weakly indistinguishable and both *always terminate* (admit no infinite
transition sequence). A high-integrity context satisfies `qualifiedRobustness` for attacker
`A` when switching from one fair-attack vector preserving strong indistinguishability to another
always yields weak indistinguishability at `(C(A), ⊤)`.

## Main definitions and results

* `Expr`, `BExpr`, `Command`: IMP expressions and commands extended with labelled declassification
  and nondeterministic endorsement expressions over natural-number values and truncated
  subtraction.
* `ExprEval`, `BExprEval`, `Step`, `Execution`: nondeterministic small-step semantics (`Step`) and
  trace executions (`Execution`).
* `AlwaysTerminates`, `alwaysTerminates_iff_no_infinite`: absence of infinite transition sequences,
  proved equivalent to accessibility under the step relation.
* `WeakIndistinguishable`, `StrongIndistinguishable`, `qualifiedRobustness`: trace-set
  indistinguishability and qualified robustness (Definitions 11 and 12).
* `fairAttack_execution_transfer`, `qualifiedRobustness_ofDetContext`: trace transfer for fair
  attacks and embedding of `RobustDeclassification` contexts showing exact agreement on
  `endorse`-free programs.

## References

* [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and Qualified
  Robustness*, J. Comput. Secur. 14(2), 2006 (§3, §4, §5, §7.1, §7.2, §7.5)][myers2006robust].
-/

@[expose] public section

namespace Cslib.Security.InformationFlow.QualifiedRobustness

open Cslib.IMP
open Cslib.Security.InformationFlow.RobustDeclassification
  (AttackAtLevel FairAttack readLevel writeLevel)

/-- Arithmetic expressions over natural-number variables and literals, parameterized by a security
level type `L : Type*` and extended with labelled declassification `declassify(e, ℓ)` and
endorsement `endorse(e, ℓ)`. As in §3.3 (Definition 1) and §7.1 of the source—and in contrast
to `RobustDeclassification.Command`, which separates `declassify` into a statement—both
`declassify` and `endorse` appear inside expressions. Genuine adaptations here are restricting
variables and constants to `ℕ` with truncated subtraction (`u - v = 0` when `u < v`) and
admitting `endorse` at arbitrary arithmetic subexpression and guard positions.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3, Definition 1; §7.1)][myers2006robust].
-/
inductive Expr (L : Type*) where
  | const (value : Nat)
  | var (name : Nat)
  | add (left right : Expr L)
  | sub (left right : Expr L)
  | mul (left right : Expr L)
  | declassify (body : Expr L) (level : L)
  | endorse (body : Expr L) (level : L)
  deriving DecidableEq, Repr

/-- Boolean expressions over `Expr L` for a security level type `L : Type*`, built from
Boolean literals (`truth`), natural-number equality (`eq`), natural-number ordering
(`le`, i.e., `≤` on `ℕ`), negation (`not`), and conjunction (`and`).

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3 and §7.1)][myers2006robust]. -/
inductive BExpr (L : Type*) where
  | truth (value : Bool)
  | eq (left right : Expr L)
  | le (left right : Expr L)
  | not (body : BExpr L)
  | and (left right : BExpr L)
  deriving DecidableEq, Repr

/-- Imperative while commands parameterized by a security level type `L : Type*` (`skip`,
assignment `x := e` to variable `x : ℕ` with `e : Expr L`, sequential composition, conditional
branching, and `while` loops). Following §3.3 and §7.1 of the source (unlike
`RobustDeclassification.Command`, which separates `declassify` into a statement), both `declassify`
and `endorse` appear inside `Expr L`, adapted here to `ℕ` values with `endorse` admitted inside
arbitrary assignment and guard expressions.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3 and §7.1)][myers2006robust]. -/
inductive Command (L : Type*) where
  | skip
  | assign (x : Nat) (e : Expr L)
  | seq (first second : Command L)
  | ite (guard : BExpr L) (thenBranch elseBranch : Command L)
  | while (guard : BExpr L) (body : Command L)
  deriving DecidableEq, Repr

namespace Expr

-- Embed an ordinary IMP arithmetic expression.
def ofAExp {L : Type*} : AExp → Expr L
  | .const n => .const n
  | .var x => .var x
  | .add a b => .add (ofAExp a) (ofAExp b)
  | .sub a b => .sub (ofAExp a) (ofAExp b)
  | .mul a b => .mul (ofAExp a) (ofAExp b)

-- Syntactic absence of `endorse` subexpressions in an arithmetic expression.
inductive EndorseFree {L : Type*} : Expr L → Prop where
  | const (n : Nat) : EndorseFree (.const n)
  | var (x : Nat) : EndorseFree (.var x)
  | add {a b : Expr L} : EndorseFree a → EndorseFree b → EndorseFree (.add a b)
  | sub {a b : Expr L} : EndorseFree a → EndorseFree b → EndorseFree (.sub a b)
  | mul {a b : Expr L} : EndorseFree a → EndorseFree b → EndorseFree (.mul a b)
  | declassify {a : Expr L} (ℓ : L) : EndorseFree a → EndorseFree (.declassify a ℓ)

theorem ofAExp_endorseFree {L : Type*} (a : AExp) : (ofAExp a : Expr L).EndorseFree := by
  induction a with
  | const n => exact .const n
  | var x => exact .var x
  | add a b iha ihb => exact .add iha ihb
  | sub a b iha ihb => exact .sub iha ihb
  | mul a b iha ihb => exact .mul iha ihb

end Expr

namespace BExpr

-- Embed an ordinary IMP Boolean expression.
def ofBExp {L : Type*} : BExp → BExpr L
  | .truth b => .truth b
  | .eq a b => .eq (.ofAExp a) (.ofAExp b)
  | .le a b => .le (.ofAExp a) (.ofAExp b)
  | .not b => .not (ofBExp b)
  | .and a b => .and (ofBExp a) (ofBExp b)

-- Syntactic absence of `endorse` subexpressions in a Boolean expression.
inductive EndorseFree {L : Type*} : BExpr L → Prop where
  | truth (b : Bool) : EndorseFree (.truth b)
  | eq {a b : Expr L} : a.EndorseFree → b.EndorseFree → EndorseFree (.eq a b)
  | le {a b : Expr L} : a.EndorseFree → b.EndorseFree → EndorseFree (.le a b)
  | not {b : BExpr L} : EndorseFree b → EndorseFree (.not b)
  | and {a b : BExpr L} : EndorseFree a → EndorseFree b → EndorseFree (.and a b)

theorem ofBExp_endorseFree {L : Type*} (b : BExp) : (ofBExp b : BExpr L).EndorseFree := by
  induction b with
  | truth b => exact .truth b
  | eq a b => exact .eq (Expr.ofAExp_endorseFree a) (Expr.ofAExp_endorseFree b)
  | le a b => exact .le (Expr.ofAExp_endorseFree a) (Expr.ofAExp_endorseFree b)
  | not b ih => exact .not ih
  | and a b iha ihb => exact .and iha ihb

end BExpr

namespace Command

-- Syntactic absence of `endorse` subexpressions anywhere in a command.
inductive EndorseFree {L : Type*} : Command L → Prop where
  | skip : EndorseFree .skip
  | assign (x : Nat) {e : Expr L} : e.EndorseFree → EndorseFree (.assign x e)
  | seq {c d : Command L} : EndorseFree c → EndorseFree d → EndorseFree (.seq c d)
  | ite {b : BExpr L} {c d : Command L} :
      b.EndorseFree → EndorseFree c → EndorseFree d → EndorseFree (.ite b c d)
  | while {b : BExpr L} {c : Command L} :
      b.EndorseFree → EndorseFree c → EndorseFree (.while b c)

end Command

/-- Nondeterministic big-step evaluation relation `ExprEval M e v` for a level type `L : Type*`,
state `M : ℕ → ℕ`, expression `e : Expr L`, and value `v : ℕ`. Unlike the source's integer
and Boolean expressions, values here are natural numbers with truncated subtraction
(`u - v = 0` for `u < v`); `declassify(a, ℓ)` evaluates to the value of `a`, whereas
`endorse(a, ℓ)` evaluates nondeterministically to any `val : ℕ` regardless of `a`
(scrambling semantics).

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3 and §7.1)][myers2006robust]. -/
inductive ExprEval {L : Type*} (M : State) : Expr L → Nat → Prop where
  | const (n : Nat) : ExprEval M (.const n) n
  | var (x : Nat) : ExprEval M (.var x) (M x)
  | add {a b : Expr L} {u v : Nat} :
      ExprEval M a u → ExprEval M b v → ExprEval M (.add a b) (u + v)
  | sub {a b : Expr L} {u v : Nat} :
      ExprEval M a u → ExprEval M b v → ExprEval M (.sub a b) (u - v)
  | mul {a b : Expr L} {u v : Nat} :
      ExprEval M a u → ExprEval M b v → ExprEval M (.mul a b) (u * v)
  | declassify {a : Expr L} (ℓ : L) {u : Nat} :
      ExprEval M a u → ExprEval M (.declassify a ℓ) u
  | endorse (a : Expr L) (ℓ : L) (val : Nat) :
      ExprEval M (.endorse a ℓ) val

/-- Nondeterministic evaluation relation `BExprEval M b r` for a level type `L : Type*`,
state `M : ℕ → ℕ`, Boolean expression `b : BExpr L`, and result `r : Bool`, evaluating `eq`
(`u = v`) and `le` (`u ≤ v`) on natural-number operand values from `ExprEval M`.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3 and §7.1)][myers2006robust]. -/
inductive BExprEval {L : Type*} (M : State) : BExpr L → Bool → Prop where
  | truth (b : Bool) : BExprEval M (.truth b) b
  | eq {a b : Expr L} {u v : Nat} :
      ExprEval M a u → ExprEval M b v → BExprEval M (.eq a b) (decide (u = v))
  | le {a b : Expr L} {u v : Nat} :
      ExprEval M a u → ExprEval M b v → BExprEval M (.le a b) (decide (u ≤ v))
  | not {b : BExpr L} {r : Bool} :
      BExprEval M b r → BExprEval M (.not b) (!r)
  | and {a b : BExpr L} {r s : Bool} :
      BExprEval M a r → BExprEval M b s → BExprEval M (.and a b) (r && s)

theorem exprEval_total {L : Type*} (M : State) (e : Expr L) : ∃ v, ExprEval M e v := by
  induction e with
  | const n => exact ⟨n, .const n⟩
  | var x => exact ⟨M x, .var x⟩
  | add a b iha ihb =>
      obtain ⟨u, hu⟩ := iha
      obtain ⟨v, hv⟩ := ihb
      exact ⟨u + v, .add hu hv⟩
  | sub a b iha ihb =>
      obtain ⟨u, hu⟩ := iha
      obtain ⟨v, hv⟩ := ihb
      exact ⟨u - v, .sub hu hv⟩
  | mul a b iha ihb =>
      obtain ⟨u, hu⟩ := iha
      obtain ⟨v, hv⟩ := ihb
      exact ⟨u * v, .mul hu hv⟩
  | declassify a ℓ ih =>
      obtain ⟨u, hu⟩ := ih
      exact ⟨u, .declassify ℓ hu⟩
  | endorse a ℓ => exact ⟨0, .endorse a ℓ 0⟩

theorem bexprEval_total {L : Type*} (M : State) (b : BExpr L) : ∃ r, BExprEval M b r := by
  induction b with
  | truth v => exact ⟨v, .truth v⟩
  | eq a b =>
      obtain ⟨u, hu⟩ := exprEval_total M a
      obtain ⟨v, hv⟩ := exprEval_total M b
      exact ⟨decide (u = v), .eq hu hv⟩
  | le a b =>
      obtain ⟨u, hu⟩ := exprEval_total M a
      obtain ⟨v, hv⟩ := exprEval_total M b
      exact ⟨decide (u ≤ v), .le hu hv⟩
  | not b ih =>
      obtain ⟨r, hr⟩ := ih
      exact ⟨!r, .not hr⟩
  | and a b iha ihb =>
      obtain ⟨r, hr⟩ := iha
      obtain ⟨s, hs⟩ := ihb
      exact ⟨r && s, .and hr hs⟩

theorem exprEval_ofAExp_iff {L : Type*} (M : State) (a : AExp) (v : Nat) :
    ExprEval M (Expr.ofAExp a : Expr L) v ↔ v = a.eval M := by
  induction a generalizing v with
  | const n =>
      constructor
      · intro h
        cases h
        rfl
      · rintro rfl
        exact .const _
  | var x =>
      constructor
      · intro h
        cases h
        rfl
      · rintro rfl
        exact .var x
  | add a b iha ihb =>
      constructor
      · intro h
        cases h with
        | add ha hb => rw [(iha _).mp ha, (ihb _).mp hb]; rfl
      · rintro rfl
        exact .add ((iha _).mpr rfl) ((ihb _).mpr rfl)
  | sub a b iha ihb =>
      constructor
      · intro h
        cases h with
        | sub ha hb => rw [(iha _).mp ha, (ihb _).mp hb]; rfl
      · rintro rfl
        exact .sub ((iha _).mpr rfl) ((ihb _).mpr rfl)
  | mul a b iha ihb =>
      constructor
      · intro h
        cases h with
        | mul ha hb => rw [(iha _).mp ha, (ihb _).mp hb]; rfl
      · rintro rfl
        exact .mul ((iha _).mpr rfl) ((ihb _).mpr rfl)

theorem bexprEval_ofBExp_iff {L : Type*} (M : State) (b : BExp) (r : Bool) :
    BExprEval M (BExpr.ofBExp b : BExpr L) r ↔ r = b.eval M := by
  induction b generalizing r with
  | truth v =>
      constructor
      · intro h
        cases h
        rfl
      · rintro rfl
        exact .truth _
  | eq a b =>
      constructor
      · intro h
        cases h with
        | eq ha hb =>
            rw [(exprEval_ofAExp_iff M a _).mp ha, (exprEval_ofAExp_iff M b _).mp hb]
            rfl
      · rintro rfl
        exact .eq ((exprEval_ofAExp_iff M a _).mpr rfl) ((exprEval_ofAExp_iff M b _).mpr rfl)
  | le a b =>
      constructor
      · intro h
        cases h with
        | le ha hb =>
            rw [(exprEval_ofAExp_iff M a _).mp ha, (exprEval_ofAExp_iff M b _).mp hb]
            rfl
      · rintro rfl
        exact .le ((exprEval_ofAExp_iff M a _).mpr rfl) ((exprEval_ofAExp_iff M b _).mpr rfl)
  | not b ih =>
      constructor
      · intro h
        cases h with
        | not hb => rw [(ih _).mp hb]; rfl
      · rintro rfl
        exact .not ((ih _).mpr rfl)
  | and a b iha ihb =>
      constructor
      · intro h
        cases h with
        | and ha hb => rw [(iha _).mp ha, (ihb _).mp hb]; rfl
      · rintro rfl
        exact .and ((iha _).mpr rfl) ((ihb _).mpr rfl)

theorem exprEval_deterministic_of_endorseFree {L : Type*} {M : State} {e : Expr L}
    (he : e.EndorseFree) {u v : Nat} (hu : ExprEval M e u) (hv : ExprEval M e v) : u = v := by
  induction he generalizing u v with
  | const => cases hu; cases hv; rfl
  | var => cases hu; cases hv; rfl
  | add _ _ iha ihb =>
      cases hu with
      | add hua hub =>
          cases hv with
          | add hva hvb => rw [iha hua hva, ihb hub hvb]
  | sub _ _ iha ihb =>
      cases hu with
      | sub hua hub =>
          cases hv with
          | sub hva hvb => rw [iha hua hva, ihb hub hvb]
  | mul _ _ iha ihb =>
      cases hu with
      | mul hua hub =>
          cases hv with
          | mul hva hvb => rw [iha hua hva, ihb hub hvb]
  | declassify _ _ ih =>
      cases hu with
      | declassify _ hua =>
          cases hv with
          | declassify _ hva => exact ih hua hva

theorem bexprEval_deterministic_of_endorseFree {L : Type*} {M : State} {b : BExpr L}
    (hb : b.EndorseFree) {r s : Bool} (hr : BExprEval M b r) (hs : BExprEval M b s) : r = s := by
  induction hb generalizing r s with
  | truth => cases hr; cases hs; rfl
  | eq ha hb =>
      cases hr with
      | eq hra hrb =>
          cases hs with
          | eq hsa hsb =>
              rw [exprEval_deterministic_of_endorseFree ha hra hsa,
                exprEval_deterministic_of_endorseFree hb hrb hsb]
  | le ha hb =>
      cases hr with
      | le hra hrb =>
          cases hs with
          | le hsa hsb =>
              rw [exprEval_deterministic_of_endorseFree ha hra hsa,
                exprEval_deterministic_of_endorseFree hb hrb hsb]
  | not _ ih =>
      cases hr with
      | not hrb =>
          cases hs with
          | not hsb => rw [ih hrb hsb]
  | and _ _ iha ihb =>
      cases hr with
      | and hra hrb =>
          cases hs with
          | and hsa hsb => rw [iha hra hsa, ihb hrb hsb]

-- Embed a declassification- and endorsement-free IMP command.
def ofAttack {L : Type*} : Cmd → Command L
  | .skip => .skip
  | .assign x e => .assign x (.ofAExp e)
  | .seq c d => .seq (ofAttack c) (ofAttack d)
  | .ite b c d => .ite (.ofBExp b) (ofAttack c) (ofAttack d)
  | .while b c => .while (.ofBExp b) (ofAttack c)

/-- High-integrity program contexts `Context L n` with `n : ℕ` holes over a security level type
`L : Type*`: closed commands `closed c` (`n = 0`), a single hole (`n = 1`), and closures under
sequencing (`m + n`), conditional branching with guard `b : BExpr L` (`m + n`), and `while`
loops with guard `b : BExpr L` (`n`). Closed subcommands may contain `declassify` and `endorse`.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§4, Definition 8; §7.1)][myers2006robust].
-/
inductive Context (L : Type*) : Nat → Type _ where
  | closed (c : Command L) : Context L 0
  | hole : Context L 1
  | seq {m n : Nat} (first : Context L m) (second : Context L n) : Context L (m + n)
  | ite {m n : Nat} (guard : BExpr L) (thenBranch : Context L m)
      (elseBranch : Context L n) : Context L (m + n)
  | while {n : Nat} (guard : BExpr L) (body : Context L n) : Context L n

/-- Hole-filling substitution `fill c a` for a security level type `L : Type*`, hole count
`n : ℕ`, context `c : Context L n`, and attack vector `a : Fin n → Cmd`, replacing each hole
`i : Fin n` with the declassification- and endorsement-free IMP command `a i` (embedded into
`Command L`). When `n = 0` (a closed context), `a` is vacuous and `fill c a` is the underlying
closed command.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§4, Definition 8; §7.1)][myers2006robust].
-/
def fill {L : Type*} {n : Nat} (c : Context L n) (a : Fin n → Cmd) : Command L :=
  match c with
  | .closed d => d
  | .hole => ofAttack (a 0)
  | .seq c d => .seq (fill c (fun i => a (Fin.castAdd _ i)))
      (fill d (fun i => a (Fin.natAdd _ i)))
  | .ite b c d => .ite b (fill c (fun i => a (Fin.castAdd _ i)))
      (fill d (fun i => a (Fin.natAdd _ i)))
  | .while b c => .while b (fill c a)

-- Configurations pair a residual command with a state.
abbrev Configuration (L : Type*) := Command L × State

/-- Transition labels on small-step execution steps: internal control steps (`internal`, written
`·`) and variable assignments `assign x` for variable index `x : ℕ`. Consistent with Figure 3 of
the source—which labels assignments by their destination variable without a separate
statement-level declassification label—and in contrast to `RobustDeclassification.Label`,
declassification occurs inside `Expr L` and emits `assign x`.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3, Figure 3; §7.1)][myers2006robust].
-/
inductive Label where
  | internal
  | assign (x : Nat)
  deriving DecidableEq, Repr

/-- Nondeterministic small-step transition relation `Step q label q'` for a level type
`L : Type*`, configurations `q, q' : Command L × (ℕ → ℕ)`, and `label : Label`. Sequencing,
conditionals (via `BExprEval`), and `while` unrolling take `internal` steps; assignments
`x := e` evaluate `e` nondeterministically via `ExprEval M e val` and emit `assign x` while
updating `M` at `x` to `val`.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3, Figure 3; §7.1)][myers2006robust].
-/
inductive Step {L : Type*} : Configuration L → Label → Configuration L → Prop where
  | assign {M : State} (x : Nat) {e : Expr L} {val : Nat} (h : ExprEval M e val) :
      Step (.assign x e, M) (.assign x) (.skip, Function.update M x val)
  | seqSkip (d : Command L) (M : State) : Step (.seq .skip d, M) .internal (d, M)
  | seqStep {c c' d : Command L} {M M' : State} {label : Label}
      (h : Step (c, M) label (c', M')) :
      Step (.seq c d, M) label (.seq c' d, M')
  | iteTrue {b : BExpr L} {c d : Command L} {M : State} (h : BExprEval M b true) :
      Step (.ite b c d, M) .internal (c, M)
  | iteFalse {b : BExpr L} {c d : Command L} {M : State} (h : BExprEval M b false) :
      Step (.ite b c d, M) .internal (d, M)
  | whileStep (b : BExpr L) (c : Command L) (M : State) :
      Step (.while b c, M) .internal (.ite b (.seq c (.while b c)) .skip, M)

theorem step_skip_false {L : Type*} {M : State} {label : Label} {q : Configuration L} :
    ¬ Step (.skip, M) label q := by
  intro h
  cases h

theorem step_progress {L : Type*} (c : Command L) (M : State) :
    c = .skip ∨ ∃ label q', Step (c, M) label q' := by
  induction c with
  | skip => exact Or.inl rfl
  | assign x e =>
      obtain ⟨v, hv⟩ := exprEval_total M e
      exact Or.inr ⟨.assign x, (.skip, Function.update M x v), .assign x hv⟩
  | seq c d ihc _ =>
      rcases ihc with rfl | ⟨l, ⟨c', M'⟩, hstep⟩
      · exact Or.inr ⟨.internal, (d, M), .seqSkip d M⟩
      · exact Or.inr ⟨l, (.seq c' d, M'), .seqStep hstep⟩
  | ite b c d _ _ =>
      obtain ⟨r, hr⟩ := bexprEval_total M b
      cases r
      · exact Or.inr ⟨.internal, (d, M), .iteFalse hr⟩
      · exact Or.inr ⟨.internal, (c, M), .iteTrue hr⟩
  | «while» b c _ =>
      exact Or.inr ⟨.internal, (.ite b (.seq c (.while b c)) .skip, M), .whileStep b c M⟩

theorem step_preserves_endorseFree {L : Type*} {c c' : Command L} {M M' : State} {label : Label}
    (hc : c.EndorseFree) (h : Step (c, M) label (c', M')) : c'.EndorseFree := by
  suffices aux : ∀ q₁ label q₂, Step q₁ label q₂ →
      q₁.1.EndorseFree → q₂.1.EndorseFree from
    aux (c, M) label (c', M') h hc
  intro q₁ label q₂ hstep hc₁
  induction hstep with
  | assign => exact .skip
  | seqSkip => cases hc₁ with | seq _ hd => exact hd
  | seqStep _ ih =>
      cases hc₁ with
      | seq h1 h2 => exact .seq (ih h1) h2
  | iteTrue => cases hc₁ with | ite _ hc _ => exact hc
  | iteFalse => cases hc₁ with | ite _ _ hd => exact hd
  | whileStep =>
      cases hc₁ with
      | «while» hb hc => exact .ite hb (.seq hc (.while hb hc)) .skip

theorem step_deterministic_of_endorseFree {L : Type*} {c : Command L} {M : State}
    (hc : c.EndorseFree) {l₁ l₂ : Label} {q₁ q₂ : Configuration L}
    (h₁ : Step (c, M) l₁ q₁) (h₂ : Step (c, M) l₂ q₂) :
    l₁ = l₂ ∧ q₁ = q₂ := by
  suffices aux : ∀ q₀ l₁ q₁, Step q₀ l₁ q₁ → q₀.1.EndorseFree →
      ∀ l₂ q₂, Step q₀ l₂ q₂ → l₁ = l₂ ∧ q₁ = q₂ from
    aux (c, M) l₁ q₁ h₁ hc l₂ q₂ h₂
  intro q₀ l₁ q₁ hstep₁ hc₀
  induction hstep₁ with
  | assign x he₁ =>
      intro l₂ q₂ hstep₂
      cases hc₀ with
      | assign _ hef =>
          cases hstep₂ with
          | assign _ he₂ =>
              rw [exprEval_deterministic_of_endorseFree hef he₁ he₂]
              exact ⟨rfl, rfl⟩
  | seqSkip d M =>
      intro l₂ q₂ hstep₂
      cases hstep₂ with
      | seqSkip => exact ⟨rfl, rfl⟩
      | seqStep h₂ => exact absurd h₂ step_skip_false
  | seqStep hs₁ ih =>
      intro l₂ q₂ hstep₂
      cases hstep₂ with
      | seqSkip => exact absurd hs₁ step_skip_false
      | seqStep hs₂ =>
          cases hc₀ with
          | seq hc₁ _ =>
              obtain ⟨rfl, hq⟩ := ih hc₁ _ _ hs₂
              cases hq
              exact ⟨rfl, rfl⟩
  | iteTrue hb₁ =>
      intro l₂ q₂ hstep₂
      cases hc₀ with
      | ite hbf _ _ =>
          cases hstep₂ with
          | iteTrue => exact ⟨rfl, rfl⟩
          | iteFalse hb₂ =>
              exact absurd
                (bexprEval_deterministic_of_endorseFree hbf hb₁ hb₂) Bool.noConfusion
  | iteFalse hb₁ =>
      intro l₂ q₂ hstep₂
      cases hc₀ with
      | ite hbf _ _ =>
          cases hstep₂ with
          | iteTrue hb₂ =>
              exact absurd
                (bexprEval_deterministic_of_endorseFree hbf hb₁ hb₂) Bool.noConfusion
          | iteFalse => exact ⟨rfl, rfl⟩
  | whileStep =>
      intro l₂ q₂ hstep₂
      cases hstep₂
      exact ⟨rfl, rfl⟩

/-- Finite execution relation `Execution q t q''` for a level type `L : Type*`, configurations
`q, q'' : Command L × (ℕ → ℕ)`, and trace `t : List (Label × Configuration L)`, recording
each transition label together with its destination configuration across zero (`nil`) or more
(`cons`) `Step` transitions from `q` to `q''`.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3 and §7.1)][myers2006robust]. -/
inductive Execution {L : Type*} :
    Configuration L → List (Label × Configuration L) → Configuration L → Prop where
  | nil (q : Configuration L) : Execution q [] q
  | cons {q q' q'' : Configuration L} {label : Label}
      {t : List (Label × Configuration L)} (h : Step q label q') (ht : Execution q' t q'') :
      Execution q ((label, q') :: t) q''

/-- Predicate `TerminatingTrace q t` for a level type `L : Type*`, configuration
`q : Command L × (ℕ → ℕ)`, and trace `t : List (Label × Configuration L)`: holds iff there
exists a final state `M : ℕ → ℕ` such that `Execution q t (.skip, M)`.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3 and §7.1)][myers2006robust]. -/
def TerminatingTrace {L : Type*} (q : Configuration L)
    (t : List (Label × Configuration L)) : Prop :=
  ∃ M : State, Execution q t (.skip, M)

/-- Existential termination `Terminates q` (`T⇓ ≠ ∅`) for a level type `L : Type*` and
configuration `q : Command L × (ℕ → ℕ)`: holds iff there exists at least one trace `t`
satisfying `TerminatingTrace q t`.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3 and §7.1)][myers2006robust]. -/
def Terminates {L : Type*} (q : Configuration L) : Prop :=
  ∃ t, TerminatingTrace q t

/-- Universal termination `AlwaysTerminates q` for a level type `L : Type*` and configuration
`q : Command L × (ℕ → ℕ)`, defined as accessibility `Acc` under the reversed single-step
relation `fun q' q => ∃ label, Step q label q'`. Equivalently, `q` admits no infinite
transition sequence (`f 0 = q` with a `Step` transition from `f n` to `f (n + 1)` for every
`n : ℕ`).

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3; §7.1,
Definition 11)][myers2006robust]. -/
def AlwaysTerminates {L : Type*} (q : Configuration L) : Prop :=
  Acc (fun q' q => ∃ label, Step q label q') q

theorem alwaysTerminates_iff_no_infinite {L : Type*} (q : Configuration L) :
    AlwaysTerminates q ↔
      ¬ ∃ f : Nat → Configuration L,
        f 0 = q ∧ ∀ n, ∃ label, Step (f n) label (f (n + 1)) := by
  let R : Configuration L → Configuration L → Prop := fun q' q => ∃ label, Step q label q'
  constructor
  · intro hacc ⟨f, hf0, hstep⟩
    have haux : ∀ q', Acc R q' → ∀ n, f n = q' → False := by
      intro q' hq'
      induction hq' with
      | intro x _ ih =>
          intro n hn
          exact ih (f (n + 1)) (hn ▸ hstep n) (n + 1) rfl
    exact haux q hacc 0 hf0
  · intro hno
    by_contra hnot
    have hstep_sub : ∀ x : {q' : Configuration L // ¬ Acc R q'},
        ∃ y : {q' : Configuration L // ¬ Acc R q'}, R y.1 x.1 := by
      rintro ⟨x, hx⟩
      by_contra hnone
      apply hx
      refine Acc.intro x fun y hy => ?_
      by_contra hyacc
      exact hnone ⟨⟨y, hyacc⟩, hy⟩
    let next : {q' : Configuration L // ¬ Acc R q'} → {q' : Configuration L // ¬ Acc R q'} :=
      fun x => Classical.choose (hstep_sub x)
    let seq : Nat → {q' : Configuration L // ¬ Acc R q'} :=
      Nat.rec ⟨q, hnot⟩ fun _ cur => next cur
    refine hno ⟨fun n => (seq n).1, rfl, fun n => ?_⟩
    exact Classical.choose_spec (hstep_sub (seq n))

theorem AlwaysTerminates.terminates {L : Type*} {q : Configuration L}
    (h : AlwaysTerminates q) : Terminates q := by
  induction h with
  | intro q _ ih =>
      rcases q with ⟨c, M⟩
      rcases step_progress c M with rfl | ⟨l, q', hstep⟩
      · exact ⟨[], M, .nil _⟩
      · obtain ⟨t, M', hexec⟩ := ih q' ⟨l, hstep⟩
        exact ⟨(l, q') :: t, M', .cons hstep hexec⟩

theorem alwaysTerminates_skip {L : Type*} (M : State) : AlwaysTerminates ((.skip : Command L), M) :=
  Acc.intro _ fun _ ⟨_, h⟩ => absurd h step_skip_false

theorem alwaysTerminates_assign {L : Type*} (x : Nat) (e : Expr L) (M : State) :
    AlwaysTerminates ((.assign x e : Command L), M) := by
  refine Acc.intro _ fun q' ⟨_, h⟩ => ?_
  cases h
  exact alwaysTerminates_skip _

theorem alwaysTerminates_seq {L : Type*} {c d : Command L} {M : State}
    (hc : AlwaysTerminates (c, M))
    (hd : ∀ t M', Execution (c, M) t (.skip, M') → AlwaysTerminates (d, M')) :
    AlwaysTerminates (.seq c d, M) := by
  suffices aux : ∀ q : Configuration L, AlwaysTerminates q →
      ∀ c₀ M₀, q = (c₀, M₀) →
        (∀ t M', Execution (c₀, M₀) t (.skip, M') → AlwaysTerminates (d, M')) →
        AlwaysTerminates (.seq c₀ d, M₀) from
    aux (c, M) hc c M rfl hd
  intro q hq
  induction hq with
  | intro q _ ih =>
      intro c₀ M₀ hqeq hd₀
      subst hqeq
      refine Acc.intro _ fun q' ⟨l, hstep⟩ => ?_
      cases hstep with
      | seqSkip => exact hd₀ [] M₀ (.nil (.skip, M₀))
      | @seqStep _ c₀' _ _ M₀' _ hs =>
          refine ih (c₀', M₀') ⟨l, hs⟩ c₀' M₀' rfl ?_
          intro t M' hexec
          exact hd₀ ((l, (c₀', M₀')) :: t) M' (.cons hs hexec)

-- Guard-only single-step `AlwaysTerminates` constructor for conditionals.
theorem alwaysTerminates_ite {L : Type*} {b : BExpr L} {c d : Command L} {M : State}
    (hc : BExprEval M b true → AlwaysTerminates (c, M))
    (hd : BExprEval M b false → AlwaysTerminates (d, M)) :
    AlwaysTerminates (.ite b c d, M) := by
  refine Acc.intro _ fun q' ⟨_, h⟩ => ?_
  cases h with
  | iteTrue hb => exact hc hb
  | iteFalse hb => exact hd hb

theorem execution_unique_of_endorseFree {L : Type*} {q : Configuration L}
    (hq : q.1.EndorseFree) {t₁ t₂ : List (Label × Configuration L)} {M₁ M₂ : State}
    (h₁ : Execution q t₁ (.skip, M₁)) (h₂ : Execution q t₂ (.skip, M₂)) :
    t₁ = t₂ ∧ M₁ = M₂ := by
  suffices aux : ∀ q₀ t₁ q₁, Execution q₀ t₁ q₁ →
      q₀.1.EndorseFree → q₁ = (.skip, M₁) →
      ∀ t₂, Execution q₀ t₂ (.skip, M₂) → t₁ = t₂ ∧ M₁ = M₂ from
    aux q t₁ (.skip, M₁) h₁ hq rfl t₂ h₂
  intro q₀ t₁ q₁ hex₁ hq₀ hq₁
  induction hex₁ with
  | nil q' =>
      intro t₂ hex₂
      subst hq₁
      cases hex₂ with
      | nil => exact ⟨rfl, rfl⟩
      | cons hs => exact absurd hs step_skip_false
  | cons hs₁ _ ih =>
      intro t₂ hex₂
      cases hex₂ with
      | nil => exact absurd hs₁ step_skip_false
      | cons hs₂ ht₂ =>
          obtain ⟨rfl, hq'⟩ := step_deterministic_of_endorseFree hq₀ hs₁ hs₂
          cases hq'
          obtain ⟨rfl, rfl⟩ := ih (step_preserves_endorseFree hq₀ hs₁) hq₁ _ ht₂
          exact ⟨rfl, rfl⟩

theorem terminates_iff_alwaysTerminates_of_endorseFree {L : Type*} {q : Configuration L}
    (hq : q.1.EndorseFree) : Terminates q ↔ AlwaysTerminates q := by
  constructor
  · rintro ⟨t, M', hexec⟩
    rw [alwaysTerminates_iff_no_infinite]
    rintro ⟨f, hf0, hstep⟩
    have hcontra : ∀ (q₀ q₁ : Configuration L) (t₀ : List (Label × Configuration L)),
        Execution q₀ t₀ q₁ → q₀.1.EndorseFree → q₁ = (.skip, M') →
        ∀ n, f n = q₀ → False := by
      intro q₀ q₁ t₀ hex hq₀ hq₁
      induction hex with
      | nil =>
          intro n hn
          subst hq₁
          obtain ⟨l, hst⟩ := hstep n
          rw [hn] at hst
          exact step_skip_false hst
      | cons hs _ ih =>
          intro n hn
          obtain ⟨l', hst⟩ := hstep n
          rw [hn] at hst
          obtain ⟨_, hfeq⟩ := step_deterministic_of_endorseFree hq₀ hst hs
          exact ih (step_preserves_endorseFree hq₀ hs) hq₁ (n + 1) hfeq
    exact hcontra q (.skip, M') t hexec hq rfl 0 hf0
  · exact AlwaysTerminates.terminates

/-- Visibility predicate `Visible Γ ℓ label` for a level type `L : Type*` with `[LE L]`,
security policy `Γ : ℕ → L`, observer level `ℓ : L`, and transition label `label : Label`:
internal transitions are never visible (`False`), and `assign x` is visible iff `Γ x ≤ ℓ`.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§3.3; §4, Definition 2)][myers2006robust].
-/
def Visible {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L) : Label → Prop
  | .internal => False
  | .assign x => Γ x ≤ ℓ

/-- Visible observation sequence `observations Γ ℓ t` for a level type `L : Type*` with
`[LE L]`, security policy `Γ : ℕ → L`, observer level `ℓ : L`, and finite trace
`t : List (Label × Configuration L)`: extracts the post-step memory `event.2.2` of every event
in `t` whose transition label satisfies `Visible Γ ℓ event.1` (assigning a variable `x` with
`Γ x ≤ ℓ`), preserving order and multiplicities.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§4, Definition 2)][myers2006robust]. -/
noncomputable def observations {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (t : List (Label × Configuration L)) : List State := by
  classical
  exact t.filterMap fun event => if Visible Γ ℓ event.1 then some event.2.2 else none

/-- High-stutter equivalence `HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂` (`t₁ ∼_ℓ t₂`)
for a level type `L : Type*` with `[LE L]`, policy `Γ : ℕ → L`, observer level `ℓ : L`,
configurations `q₁, q₂ : Command L × (ℕ → ℕ)`, and traces `t₁, t₂ : List _`: requires
the state lists `q₁.2 :: observations Γ ℓ t₁` and `q₂.2 :: observations Γ ℓ t₂`
(initial state followed by visible post-assignment states) to have equal length and agree
pointwise on every variable `x` satisfying `Γ x ≤ ℓ`.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§4, Definitions 2 and 3)][myers2006robust].
-/
def HighStutterEquiv {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) (t₁ t₂ : List (Label × Configuration L)) : Prop :=
  List.Forall₂ (LowEquiv Γ ℓ)
    (q₁.2 :: observations Γ ℓ t₁) (q₂.2 :: observations Γ ℓ t₂)

theorem highStutterEquiv_refl {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q : Configuration L) (t : List (Label × Configuration L)) :
    HighStutterEquiv Γ ℓ q q t t := by
  suffices aux : ∀ l : List State, List.Forall₂ (LowEquiv Γ ℓ) l l from aux _
  intro l
  induction l with
  | nil => exact .nil
  | cons x xs ih => exact .cons (LowEquiv.refl Γ ℓ x) ih

theorem highStutterEquiv_symm {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {q₁ q₂ : Configuration L} {t₁ t₂ : List (Label × Configuration L)}
    (h : HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂) :
    HighStutterEquiv Γ ℓ q₂ q₁ t₂ t₁ := by
  suffices aux : ∀ {l₁ l₂ : List State},
      List.Forall₂ (LowEquiv Γ ℓ) l₁ l₂ →
        List.Forall₂ (LowEquiv Γ ℓ) l₂ l₁ from aux h
  intro l₁ l₂ hl
  induction hl with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons hxy.symm ih

theorem highStutterEquiv_trans {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {q₁ q₂ q₃ : Configuration L} {t₁ t₂ t₃ : List (Label × Configuration L)}
    (h₁₂ : HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂)
    (h₂₃ : HighStutterEquiv Γ ℓ q₂ q₃ t₂ t₃) :
    HighStutterEquiv Γ ℓ q₁ q₃ t₁ t₃ := by
  suffices aux : ∀ {l₁ l₂ l₃ : List State},
      List.Forall₂ (LowEquiv Γ ℓ) l₁ l₂ → List.Forall₂ (LowEquiv Γ ℓ) l₂ l₃ →
        List.Forall₂ (LowEquiv Γ ℓ) l₁ l₃ from aux h₁₂ h₂₃
  intro l₁ l₂ l₃ h1 h2
  induction h1 generalizing l₃ with
  | nil => cases h2; exact .nil
  | cons hxy _ ih =>
      cases h2 with
      | cons hyz hz => exact .cons (hxy.trans hyz) (ih hz)

theorem Execution.append {L : Type*} {q₁ q₂ q₃ : Configuration L}
    {t₁ t₂ : List (Label × Configuration L)}
    (h₁ : Execution q₁ t₁ q₂) (h₂ : Execution q₂ t₂ q₃) :
    Execution q₁ (t₁ ++ t₂) q₃ := by
  induction h₁ with
  | nil => exact h₂
  | cons hs _ ih => exact .cons hs (ih h₂)

theorem Execution.seq_mono {L : Type*} {c c' d : Command L} {M M' : State}
    {t : List (Label × Configuration L)} (h : Execution (c, M) t (c', M')) :
    Execution (.seq c d, M)
      (t.map fun e => (e.1, (.seq e.2.1 d, e.2.2))) (.seq c' d, M') := by
  suffices aux : ∀ (q₁ : Configuration L) (t₀ : List (Label × Configuration L))
      (q₂ : Configuration L), Execution q₁ t₀ q₂ →
      ∀ c₁ M₁ c₂ M₂, q₁ = (c₁, M₁) → q₂ = (c₂, M₂) →
        Execution (.seq c₁ d, M₁)
          (t₀.map fun e => (e.1, (.seq e.2.1 d, e.2.2))) (.seq c₂ d, M₂) from
    aux (c, M) t (c', M') h c M c' M' rfl rfl
  intro q₁ t₀ q₂ hex
  induction hex with
  | nil q =>
      intro c₁ M₁ c₂ M₂ hq₁ hq₂
      rw [hq₁] at hq₂
      cases hq₂
      exact .nil _
  | cons hs _ ih =>
      intro c₁ M₁ c₂ M₂ hq₁ hq₂
      subst hq₁
      exact .cons (.seqStep hs) (ih _ _ _ _ rfl hq₂)

theorem observations_append {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (t₁ t₂ : List (Label × Configuration L)) :
    observations Γ ℓ (t₁ ++ t₂) = observations Γ ℓ t₁ ++ observations Γ ℓ t₂ := by
  simp [observations, List.filterMap_append]

theorem observations_map_seq {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (d : Command L) (t : List (Label × Configuration L)) :
    observations Γ ℓ (t.map fun e => (e.1, (.seq e.2.1 d, e.2.2))) =
      observations Γ ℓ t := by
  unfold observations
  rw [List.filterMap_map]
  rfl

theorem Execution.seq_split {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    {c d : Command L} {M M'' : State} {t : List (Label × Configuration L)}
    (h : Execution (.seq c d, M) t (.skip, M'')) :
    ∃ t₁ t₂ M', Execution (c, M) t₁ (.skip, M') ∧ Execution (d, M') t₂ (.skip, M'') ∧
      observations Γ ℓ t = observations Γ ℓ t₁ ++ observations Γ ℓ t₂ := by
  suffices aux : ∀ (q₁ : Configuration L) (t₀ : List (Label × Configuration L))
      (q₂ : Configuration L), Execution q₁ t₀ q₂ →
      ∀ c₁ M₁, q₁ = (.seq c₁ d, M₁) → q₂ = (.skip, M'') →
        ∃ t₁ t₂ M', Execution (c₁, M₁) t₁ (.skip, M') ∧
          Execution (d, M') t₂ (.skip, M'') ∧
          observations Γ ℓ t₀ = observations Γ ℓ t₁ ++ observations Γ ℓ t₂ from
    aux _ t _ h c M rfl rfl
  intro q₁ t₀ q₂ hex
  induction hex with
  | nil q =>
      intro c₁ M₁ hq₁ hq₂
      rw [hq₁] at hq₂
      cases hq₂
  | @cons q q' q'' lbl t' hstep hrest ih =>
      intro c₁ M₁ hq₁ hq₂
      rw [hq₁] at hstep
      cases hstep with
      | seqSkip =>
          rw [hq₂] at hrest
          refine ⟨[], t', M₁, .nil _, hrest, ?_⟩
          simp [observations, Visible]
      | @seqStep _ c₁' _ _ M₁' _ hs =>
          obtain ⟨t₁, t₂, M', h₁, h₂, hobs⟩ := ih c₁' M₁' rfl hq₂
          refine ⟨(lbl, (c₁', M₁')) :: t₁, t₂, M', .cons hs h₁, h₂, ?_⟩
          by_cases hv : Visible Γ ℓ lbl
          · simpa [observations, hv] using congrArg (M₁' :: ·) hobs
          · simpa [observations, hv] using hobs

private theorem step_seq_cases {L : Type*} {c d : Command L} {M : State}
    {l : Label} {q' : Configuration L} (h : Step (.seq c d, M) l q') :
    (c = .skip ∧ l = .internal ∧ q' = (d, M)) ∨
    (∃ c' M', Step (c, M) l (c', M') ∧ q' = (.seq c' d, M')) := by
  match h with
  | .seqSkip _ _ => exact Or.inl ⟨rfl, rfl, rfl⟩
  | .seqStep hs => exact Or.inr ⟨_, _, hs, rfl⟩

private theorem attackAtLevel_step_transfer {L : Type*} [LE L] (Γ : Nat → L) (ℓ₀ ℓ : L)
    (hℓ : ℓ₀ ≤ ℓ) {a : Cmd} {c' : Command L} {M₁ M₁' M₂ : State} {label : Label}
    (ha : AttackAtLevel Γ ℓ₀ a) (hlow : LowEquiv Γ ℓ M₁ M₂)
    (hstep : Step (ofAttack a, M₁) label (c', M₁')) :
    ∃ a' M₂', c' = ofAttack a' ∧ AttackAtLevel Γ ℓ₀ a' ∧
      Step (L := L) (ofAttack a, M₂) label (ofAttack a', M₂') ∧
      LowEquiv Γ ℓ M₁' M₂' := by
  induction a generalizing c' M₁' label with
  | skip => exact absurd hstep step_skip_false
  | assign x e =>
      rcases ha with ⟨hx, he⟩
      cases hstep with
      | assign _ hev =>
          obtain rfl : _ = e.eval M₁ := (exprEval_ofAExp_iff M₁ e _).mp hev
          have heq : e.eval M₁ = e.eval M₂ :=
            (eval_coincidence M₁ M₂).1 e fun y hy =>
              hlow (show Γ y ≤ ℓ from (he y hy).symm ▸ hℓ)
          refine ⟨.skip, Function.update M₂ x (e.eval M₂), rfl, trivial,
            .assign x ((exprEval_ofAExp_iff M₂ e _).mpr rfl), ?_⟩
          exact hlow.update (fun _ => heq)
  | seq a₁ a₂ iha₁ _ =>
      rcases ha with ⟨ha₁, ha₂⟩
      rcases step_seq_cases hstep with ⟨hc, rfl, hq'⟩ | ⟨c₁', M₁', hs, hq'⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq'
        cases a₁ with
        | skip =>
            exact ⟨a₂, M₂, rfl, ha₂,
              .seqSkip (ofAttack a₂ : Command L) M₂, hlow⟩
        | assign _ _ | seq _ _ | ite _ _ _ | «while» _ _ =>
            cases hc
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq'
        obtain ⟨a₁', M₂', rfl, ha₁', hstep₂, hlow'⟩ := iha₁ ha₁ hs
        exact ⟨.seq a₁' a₂, M₂', rfl, ⟨ha₁', ha₂⟩, .seqStep hstep₂, hlow'⟩
  | ite b a₁ a₂ _ _ =>
      rcases ha with ⟨hb, ha₁, ha₂⟩
      have hbeq : b.eval M₁ = b.eval M₂ :=
        (eval_coincidence M₁ M₂).2 b fun y hy =>
          hlow (show Γ y ≤ ℓ from (hb y hy).symm ▸ hℓ)
      cases hstep with
      | iteTrue hb₁ =>
          have hb₂ : BExprEval M₂ (.ofBExp b : BExpr L) true :=
            (bexprEval_ofBExp_iff (L := L) M₂ b true).mpr
              (((bexprEval_ofBExp_iff M₁ b true).mp hb₁).trans hbeq)
          exact ⟨a₁, M₂, rfl, ha₁, .iteTrue hb₂, hlow⟩
      | iteFalse hb₁ =>
          have hb₂ : BExprEval M₂ (.ofBExp b : BExpr L) false :=
            (bexprEval_ofBExp_iff (L := L) M₂ b false).mpr
              (((bexprEval_ofBExp_iff M₁ b false).mp hb₁).trans hbeq)
          exact ⟨a₂, M₂, rfl, ha₂, .iteFalse hb₂, hlow⟩
  | «while» b a _ =>
      rcases ha with ⟨hb, ha'⟩
      cases hstep
      exact ⟨.ite b (.seq a (.while b a)) .skip, M₂, rfl,
        ⟨hb, ⟨ha', ⟨hb, ha'⟩⟩, trivial⟩, .whileStep _ _ M₂, hlow⟩

/-- For security component types `C, I : Type*` with `[LE C]`, `[LE I]`, `[OrderTop I]`,
policy `Γ : ℕ → C × I`, attacker point `A : C × I`, and fair attack `a : Cmd`
(`FairAttack Γ A a`, meaning all variables read or written by `a` have a uniform level
`ℓ₀` with `ℓ₀.1 ≤ A.1` and `A.2 ≤ ℓ₀.2`), any two initial states
`M₁, M₂ : ℕ → ℕ` agreeing on all variables `x` with `Γ x ≤ (A.1, ⊤)` preserve that
equivalence on every step:
a terminating execution of `a` (embedded into `Command (C × I)` without declassification or
endorsement) from `M₁` to `(.skip, M₁')` with trace `t₁` transfers to a terminating
execution of `a` from `M₂` to `(.skip, M₂')` with trace `t₂` whose visible `observations`
at `(A.1, ⊤)` agree pointwise up to `(A.1, ⊤)`-low-equivalence and whose final states
`M₁', M₂'` agree at `(A.1, ⊤)`.

Source: derived here from [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust
Declassification and Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§5, Propositions 3
and 4)][myers2006robust]. -/
theorem fairAttack_execution_transfer {C I : Type*} [LE C] [LE I] [OrderTop I]
    {Γ : Nat → C × I} {A : C × I} {a : Cmd} (ha : FairAttack Γ A a)
    {M₁ M₁' M₂ : State} {t₁ : List (Label × Configuration (C × I))}
    (hlow : LowEquiv Γ (readLevel A) M₁ M₂)
    (hex : Execution (ofAttack a, M₁) t₁ (.skip, M₁')) :
    ∃ t₂ M₂', Execution (ofAttack a, M₂) t₂ (.skip, M₂') ∧
      List.Forall₂ (LowEquiv Γ (readLevel A))
        (observations Γ (readLevel A) t₁) (observations Γ (readLevel A) t₂) ∧
      LowEquiv Γ (readLevel A) M₁' M₂' := by
  obtain ⟨ℓ₀, hC, _, ha₀⟩ := ha
  have hℓ : ℓ₀ ≤ readLevel A := ⟨hC, le_top⟩
  suffices aux : ∀ (t₁ : List (Label × Configuration (C × I)))
      (c₁ c₂ : Command (C × I)) (s₁ s₂ : State),
      Execution (c₁, s₁) t₁ (c₂, M₁') →
      ∀ a₀, c₁ = ofAttack a₀ → c₂ = .skip → AttackAtLevel Γ ℓ₀ a₀ →
        LowEquiv Γ (readLevel A) s₁ s₂ →
        ∃ t₂ M₂', Execution (ofAttack a₀, s₂) t₂ (.skip, M₂') ∧
          List.Forall₂ (LowEquiv Γ (readLevel A))
            (observations Γ (readLevel A) t₁) (observations Γ (readLevel A) t₂) ∧
          LowEquiv Γ (readLevel A) M₁' M₂' from
    aux t₁ _ _ _ _ hex a rfl rfl ha₀ hlow
  intro t₁
  induction t₁ with
  | nil =>
      intro c₁ c₂ s₁ s₂ hex₁ a₀ hc₁ hc₂ _ hls
      cases hex₁
      rw [hc₁] at hc₂
      cases a₀ with
      | skip => exact ⟨[], s₂, .nil _, .nil, hls⟩
      | assign _ _ | seq _ _ | ite _ _ _ | «while» _ _ =>
          simp only [ofAttack] at hc₂
          cases hc₂
  | cons hd tl ih =>
      intro c₁ c₂ s₁ s₂ hex₁ a₀ hc₁ hc₂ ha₀ hls
      cases hex₁ with
      | @cons _ q' _ lbl _ hs hrest =>
          rcases q' with ⟨c₁', s₁'⟩
          subst hc₁
          obtain ⟨a₀', s₂', rfl, ha₀', hs₂, hls'⟩ :=
            attackAtLevel_step_transfer Γ ℓ₀ (readLevel A) hℓ ha₀ hls hs
          obtain ⟨t₂, M₂', hrest₂, hobs, hfin⟩ :=
            ih _ _ _ _ hrest a₀' rfl hc₂ ha₀' hls'
          refine ⟨(lbl, (ofAttack a₀', s₂')) :: t₂, M₂', .cons hs₂ hrest₂, ?_, hfin⟩
          by_cases hv : Visible Γ (readLevel A) lbl
          · simpa [observations, hv] using And.intro hls' hobs
          · simpa [observations, hv] using hobs

/-- **Weak indistinguishability on trace sets.** For a level type `L : Type*` with `[LE L]`,
policy `Γ : ℕ → L`, observer level `ℓ : L`, and configurations
`q₁, q₂ : Configuration L`, weak indistinguishability
`WeakIndistinguishable Γ ℓ q₁ q₂` (`q₁ ≈_ℓ q₂`) holds iff whenever both
`q₁` and `q₂` have at least one terminating trace (`Terminates q₁` and `Terminates q₂`),
every terminating trace of `q₁` is high-stutter equivalent at `ℓ` (agreeing on initial
memory and visible assignment states) to some terminating trace of `q₂`, and symmetrically.
If either configuration has no terminating trace, the relation holds vacuously.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§7.1, Definition 11)][myers2006robust]. -/
def WeakIndistinguishable {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) : Prop :=
  Terminates q₁ → Terminates q₂ →
    (∀ t₁, TerminatingTrace q₁ t₁ →
      ∃ t₂, TerminatingTrace q₂ t₂ ∧ HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂) ∧
    (∀ t₂, TerminatingTrace q₂ t₂ →
      ∃ t₁, TerminatingTrace q₁ t₁ ∧ HighStutterEquiv Γ ℓ q₁ q₂ t₁ t₂)

theorem WeakIndistinguishable.symm {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {q₁ q₂ : Configuration L} (h : WeakIndistinguishable Γ ℓ q₁ q₂) :
    WeakIndistinguishable Γ ℓ q₂ q₁ := by
  intro ht₂ ht₁
  obtain ⟨h₁₂, h₂₁⟩ := h ht₁ ht₂
  refine ⟨fun t₂ ht => ?_, fun t₁ ht => ?_⟩
  · obtain ⟨t₁, ht', heq⟩ := h₂₁ t₂ ht
    exact ⟨t₁, ht', highStutterEquiv_symm heq⟩
  · obtain ⟨t₂, ht', heq⟩ := h₁₂ t₁ ht
    exact ⟨t₂, ht', highStutterEquiv_symm heq⟩

/-- **Strong indistinguishability on trace sets.** For a level type `L : Type*` with `[LE L]`,
policy `Γ : ℕ → L`, observer level `ℓ : L`, and configurations
`q₁, q₂ : Configuration L`, strong indistinguishability
`StrongIndistinguishable Γ ℓ q₁ q₂` (`q₁ ≅_ℓ q₂`) holds iff both `q₁` and `q₂`
always terminate (admit no infinite transition sequences, `AlwaysTerminates`) and are weakly
indistinguishable at `ℓ` (`WeakIndistinguishable Γ ℓ q₁ q₂`).

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§7.1, Definition 11)][myers2006robust]. -/
def StrongIndistinguishable {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (q₁ q₂ : Configuration L) : Prop :=
  AlwaysTerminates q₁ ∧ AlwaysTerminates q₂ ∧ WeakIndistinguishable Γ ℓ q₁ q₂

theorem StrongIndistinguishable.lowEquiv_init {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {q₁ q₂ : Configuration L} (h : StrongIndistinguishable Γ ℓ q₁ q₂) :
    LowEquiv Γ ℓ q₁.2 q₂.2 := by
  obtain ⟨t₁, ht₁⟩ := h.1.terminates
  obtain ⟨t₂, ht₂⟩ := h.2.1.terminates
  obtain ⟨h₁₂, _⟩ := h.2.2 ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
  obtain ⟨t₂', _, heq⟩ := h₁₂ t₁ ht₁
  cases heq with
  | cons hinit _ => exact hinit

theorem StrongIndistinguishable.symm {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {q₁ q₂ : Configuration L} (h : StrongIndistinguishable Γ ℓ q₁ q₂) :
    StrongIndistinguishable Γ ℓ q₂ q₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem StrongIndistinguishable.trans {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {q₁ q₂ q₃ : Configuration L}
    (h₁₂ : StrongIndistinguishable Γ ℓ q₁ q₂)
    (h₂₃ : StrongIndistinguishable Γ ℓ q₂ q₃) :
    StrongIndistinguishable Γ ℓ q₁ q₃ := by
  refine ⟨h₁₂.1, h₂₃.2.1, fun _ _ => ?_⟩
  obtain ⟨ht₁, ht₁'⟩ := h₁₂.1.terminates
  obtain ⟨ht₂, ht₂'⟩ := h₁₂.2.1.terminates
  obtain ⟨ht₃, ht₃'⟩ := h₂₃.2.1.terminates
  obtain ⟨f₁₂, f₂₁⟩ := h₁₂.2.2 ⟨ht₁, ht₁'⟩ ⟨ht₂, ht₂'⟩
  obtain ⟨f₂₃, f₃₂⟩ := h₂₃.2.2 ⟨ht₂, ht₂'⟩ ⟨ht₃, ht₃'⟩
  constructor
  · intro t₁ h1
    obtain ⟨t₂, h2, e₁₂⟩ := f₁₂ t₁ h1
    obtain ⟨t₃, h3, e₂₃⟩ := f₂₃ t₂ h2
    exact ⟨t₃, h3, highStutterEquiv_trans e₁₂ e₂₃⟩
  · intro t₃ h3
    obtain ⟨t₂, h2, e₂₃⟩ := f₃₂ t₃ h3
    obtain ⟨t₁, h1, e₁₂⟩ := f₂₁ t₂ h2
    exact ⟨t₁, h1, highStutterEquiv_trans e₁₂ e₂₃⟩

/-- **Qualified robustness.** For confidentiality and integrity types `C, I : Type*` with
`[LE C]`, `[LE I]`, and `[OrderTop I]`, policy `Γ : ℕ → C × I`, attacker point `A : C × I`,
and hole count `n : ℕ`, a high-integrity context `c : Context (C × I) n` satisfies
`qualifiedRobustness Γ A c` iff for all initial states `M₁, M₂ : ℕ → ℕ` and attack
vectors `a, a' : Fin n → Cmd` such that every `a i` and `a' i` is a fair attack for `A`
(all read and written variables have a uniform level `ℓ₀` with `ℓ₀.1 ≤ A.1` and
`A.2 ≤ ℓ₀.2`), strong indistinguishability (`AlwaysTerminates` plus weak
indistinguishability) of `(fill c a, M₁)` and `(fill c a, M₂)` at observer level `(A.1, ⊤)`
implies weak indistinguishability of `(fill c a', M₁)` and `(fill c a', M₂)` at `(A.1, ⊤)`
(i.e., if both terminate at least once, every terminating trace of one matches a terminating
trace of the other at initial and `(A.1, ⊤)`-visible assignment states). When `n = 0`, all
attack vectors coincide and this holds for every closed context.

Source: [A. C. Myers, A. Sabelfeld, and S. Zdancewic, *Enforcing Robust Declassification and
Qualified Robustness*, J. Comput. Secur. 14(2), 2006 (§7.1, Definition 12)][myers2006robust]. -/
def qualifiedRobustness {C I : Type*} [LE C] [LE I] [OrderTop I]
    (Γ : Nat → C × I) (A : C × I) {n : Nat} (c : Context (C × I) n) : Prop :=
  ∀ (M₁ M₂ : State) (a a' : Fin n → Cmd),
    (∀ i, FairAttack Γ A (a i)) → (∀ i, FairAttack Γ A (a' i)) →
      StrongIndistinguishable Γ (readLevel A) (fill c a, M₁) (fill c a, M₂) →
        WeakIndistinguishable Γ (readLevel A) (fill c a', M₁) (fill c a', M₂)

theorem qualifiedRobustness_zero_holes {C I : Type*} [LE C] [LE I] [OrderTop I]
    (Γ : Nat → C × I) (A : C × I) (c : Context (C × I) 0) :
    qualifiedRobustness Γ A c := by
  intro M₁ M₂ a a' _ _ h
  obtain rfl : a' = a := Subsingleton.elim _ _
  exact h.2.2

-- Embed a deterministic command from `RobustDeclassification`.
def ofDetCommand {L : Type*} : RobustDeclassification.Command L → Command L
  | .skip => .skip
  | .assign x e => .assign x (.ofAExp e)
  | .declassify x e ℓ => .assign x (.declassify (.ofAExp e) ℓ)
  | .seq c d => .seq (ofDetCommand c) (ofDetCommand d)
  | .ite b c d => .ite (.ofBExp b) (ofDetCommand c) (ofDetCommand d)
  | .while b c => .while (.ofBExp b) (ofDetCommand c)

-- Embed a high-integrity context from `RobustDeclassification`.
def ofDetContext {L : Type*} : ∀ {n : Nat}, RobustDeclassification.Context L n → Context L n
  | _, .closed c => .closed (ofDetCommand c)
  | _, .hole => .hole
  | _, .seq c d => .seq (ofDetContext c) (ofDetContext d)
  | _, .ite b c d => .ite (.ofBExp b) (ofDetContext c) (ofDetContext d)
  | _, .while b c => .while (.ofBExp b) (ofDetContext c)

theorem ofDetCommand_ofAttack {L : Type*} (a : Cmd) :
    ofDetCommand (RobustDeclassification.ofAttack a : RobustDeclassification.Command L) =
      ofAttack a := by
  induction a with
  | skip => rfl
  | assign => rfl
  | seq _ _ ih1 ih2 => simp [ofDetCommand, RobustDeclassification.ofAttack, ofAttack, ih1, ih2]
  | ite _ _ _ ih1 ih2 => simp [ofDetCommand, RobustDeclassification.ofAttack, ofAttack, ih1, ih2]
  | «while» _ _ ih => simp [ofDetCommand, RobustDeclassification.ofAttack, ofAttack, ih]

theorem fill_ofDetContext {L : Type*} {n : Nat}
    (c : RobustDeclassification.Context L n) (a : Fin n → Cmd) :
    fill (ofDetContext c) a = ofDetCommand (RobustDeclassification.fill c a) := by
  induction c with
  | closed => rfl
  | hole => exact (ofDetCommand_ofAttack (a 0)).symm
  | seq c d ihc ihd =>
      simp [ofDetContext, fill, RobustDeclassification.fill, ofDetCommand, ihc, ihd]
  | ite b c d ihc ihd =>
      simp [ofDetContext, fill, RobustDeclassification.fill, ofDetCommand, ihc, ihd]
  | «while» b c ih =>
      simp [ofDetContext, fill, RobustDeclassification.fill, ofDetCommand, ih]

theorem ofDetCommand_endorseFree {L : Type*} (c : RobustDeclassification.Command L) :
    (ofDetCommand c).EndorseFree := by
  induction c with
  | skip => exact .skip
  | assign x e => exact .assign x (Expr.ofAExp_endorseFree e)
  | declassify x e ℓ => exact .assign x (.declassify ℓ (Expr.ofAExp_endorseFree e))
  | seq _ _ ih1 ih2 => exact .seq ih1 ih2
  | ite b _ _ ih1 ih2 => exact .ite (BExpr.ofBExp_endorseFree b) ih1 ih2
  | «while» b _ ih => exact .while (BExpr.ofBExp_endorseFree b) ih

private def ofDetLabel {L : Type*} : RobustDeclassification.Label L → Label
  | .internal => .internal
  | .assign x => .assign x
  | .declassify x _ => .assign x

private def ofDetEvent {L : Type*} :
    RobustDeclassification.Label L × RobustDeclassification.Configuration L →
      Label × Configuration L
  | (l, (c, M)) => (ofDetLabel l, (ofDetCommand c, M))

private theorem visible_ofDetLabel {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (l : RobustDeclassification.Label L) :
    Visible Γ ℓ (ofDetLabel l) ↔ RobustDeclassification.Visible Γ ℓ l := by
  cases l <;> rfl

private theorem observations_map_ofDetEvent {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (t : List (RobustDeclassification.Label L × RobustDeclassification.Configuration L)) :
    observations Γ ℓ (t.map ofDetEvent) = RobustDeclassification.observations Γ ℓ t := by
  unfold observations RobustDeclassification.observations
  rw [List.filterMap_map]
  congr 1
  funext ⟨l, c, M⟩
  simp only [Function.comp_apply, ofDetEvent]
  by_cases hv : RobustDeclassification.Visible Γ ℓ l
  · have hv' : Visible Γ ℓ (ofDetLabel l) := (visible_ofDetLabel Γ ℓ l).mpr hv
    simp [hv, hv']
  · have hv' : ¬ Visible Γ ℓ (ofDetLabel l) := fun h => hv ((visible_ofDetLabel Γ ℓ l).mp h)
    simp [hv, hv']

private theorem step_ofDetCommand_forward {L : Type*}
    {c c' : RobustDeclassification.Command L} {M M' : State} {l : RobustDeclassification.Label L}
    (h : RobustDeclassification.Step (c, M) l (c', M')) :
    Step (ofDetCommand c, M) (ofDetLabel l) (ofDetCommand c', M') := by
  suffices aux : ∀ q l q', RobustDeclassification.Step q l q' →
      Step (ofDetCommand q.1, q.2) (ofDetLabel l) (ofDetCommand q'.1, q'.2) from
    aux (c, M) l (c', M') h
  intro q l q' hstep
  induction hstep with
  | assign M x e =>
      exact .assign x ((exprEval_ofAExp_iff M e (e.eval M)).mpr rfl)
  | declassify M x e ℓ =>
      exact .assign x (.declassify ℓ ((exprEval_ofAExp_iff M e (e.eval M)).mpr rfl))
  | seqSkip d M => exact .seqSkip (ofDetCommand d) M
  | seqStep _ ih => exact .seqStep ih
  | iteTrue hb => exact .iteTrue ((bexprEval_ofBExp_iff _ _ true).mpr hb.symm)
  | iteFalse hb => exact .iteFalse ((bexprEval_ofBExp_iff _ _ false).mpr hb.symm)
  | whileStep b c M => exact .whileStep (.ofBExp b) (ofDetCommand c) M

private theorem step_ofDetCommand_backward {L : Type*}
    {c : RobustDeclassification.Command L} {M : State} {l : Label} {q' : Configuration L}
    (h : Step (ofDetCommand c, M) l q') :
    ∃ l₀ c₀' M', RobustDeclassification.Step (c, M) l₀ (c₀', M') ∧
      l = ofDetLabel l₀ ∧ q' = (ofDetCommand c₀', M') := by
  induction c generalizing l q' with
  | skip => exact absurd h step_skip_false
  | assign x e =>
      cases h with
      | assign _ he =>
          obtain rfl : _ = e.eval M := (exprEval_ofAExp_iff M e _).mp he
          exact ⟨.assign x, .skip, _, .assign M x e, rfl, rfl⟩
  | declassify x e ℓ =>
      cases h with
      | assign _ he =>
          cases he with
          | declassify _ he' =>
              obtain rfl : _ = e.eval M := (exprEval_ofAExp_iff M e _).mp he'
              exact ⟨.declassify x ℓ, .skip, _, .declassify M x e ℓ, rfl, rfl⟩
  | seq c d ihc _ =>
      rcases step_seq_cases h with ⟨hc, rfl, rfl⟩ | ⟨c', M', hs, rfl⟩
      · cases c with
        | skip => exact ⟨.internal, d, M, .seqSkip d M, rfl, rfl⟩
        | assign | declassify | seq | ite | «while» => cases hc
      · obtain ⟨l₀, c₀', _, hdet, rfl, hq'⟩ := ihc hs
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq'
        exact ⟨l₀, .seq c₀' d, _, .seqStep hdet, rfl, rfl⟩
  | ite b c d _ _ =>
      cases h with
      | iteTrue hb =>
          exact ⟨.internal, c, M,
            .iteTrue ((bexprEval_ofBExp_iff M b true).mp hb).symm, rfl, rfl⟩
      | iteFalse hb =>
          exact ⟨.internal, d, M,
            .iteFalse ((bexprEval_ofBExp_iff M b false).mp hb).symm, rfl, rfl⟩
  | «while» b c _ =>
      cases h
      exact ⟨.internal, .ite b (.seq c (.while b c)) .skip, M, .whileStep b c M, rfl, rfl⟩

private theorem execution_ofDetCommand_forward {L : Type*}
    {c c' : RobustDeclassification.Command L} {M M' : State}
    {t : List (RobustDeclassification.Label L × RobustDeclassification.Configuration L)}
    (h : RobustDeclassification.Execution (c, M) t (c', M')) :
    Execution (ofDetCommand c, M) (t.map ofDetEvent) (ofDetCommand c', M') := by
  suffices aux : ∀ q t₀ q', RobustDeclassification.Execution q t₀ q' →
      Execution (ofDetCommand q.1, q.2) (t₀.map ofDetEvent) (ofDetCommand q'.1, q'.2) from
    aux (c, M) t (c', M') h
  intro q t₀ q' hex
  induction hex with
  | nil q => exact .nil _
  | cons hs _ ih => exact .cons (step_ofDetCommand_forward hs) ih

private theorem execution_ofDetCommand_backward {L : Type*}
    {c : RobustDeclassification.Command L} {M M' : State} {t : List (Label × Configuration L)}
    (h : Execution (ofDetCommand c, M) t (.skip, M')) :
    ∃ t₀, RobustDeclassification.Execution (c, M) t₀ (.skip, M') ∧
      t = t₀.map ofDetEvent := by
  suffices aux : ∀ (q₁ : Configuration L) (t' : List (Label × Configuration L))
      (q₂ : Configuration L), Execution q₁ t' q₂ →
      ∀ c₁ M₁, q₁ = (ofDetCommand c₁, M₁) → q₂ = (.skip, M') →
        ∃ t₀, RobustDeclassification.Execution (c₁, M₁) t₀ (.skip, M') ∧
          t' = t₀.map ofDetEvent from
    aux _ t _ h c M rfl rfl
  intro q₁ t' q₂ hex
  induction hex with
  | nil q =>
      intro c₁ M₁ hq₁ hq₂
      rw [hq₁] at hq₂
      obtain ⟨hc, rfl⟩ := Prod.mk.inj hq₂
      have hc₁ : c₁ = .skip := by
        cases c₁ <;> simp [ofDetCommand] at hc ⊢
      subst hc₁
      exact ⟨[], .nil _, rfl⟩
  | cons hstep _ ih =>
      intro c₁ M₁ hq₁ hq₂
      rw [hq₁] at hstep
      obtain ⟨l₀, c₀', M'', hdet, rfl, rfl⟩ := step_ofDetCommand_backward hstep
      obtain ⟨t₀, hex₀, rfl⟩ := ih c₀' M'' rfl hq₂
      exact ⟨(l₀, (c₀', M'')) :: t₀, .cons hdet hex₀, rfl⟩

private theorem terminatingTrace_ofDetCommand_iff {L : Type*}
    {c : RobustDeclassification.Command L} {M : State} {t : List (Label × Configuration L)} :
    TerminatingTrace (ofDetCommand c, M) t ↔
      ∃ t₀, RobustDeclassification.TerminatingTrace (c, M) t₀ ∧
        t = t₀.map ofDetEvent := by
  constructor
  · rintro ⟨M', hex⟩
    obtain ⟨t₀, hex₀, rfl⟩ := execution_ofDetCommand_backward hex
    exact ⟨t₀, ⟨M', hex₀⟩, rfl⟩
  · rintro ⟨t₀, ⟨M', hex₀⟩, rfl⟩
    exact ⟨M', execution_ofDetCommand_forward hex₀⟩

theorem weakIndistinguishable_ofDetCommand {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (c₁ c₂ : RobustDeclassification.Command L) (M₁ M₂ : State) :
    WeakIndistinguishable Γ ℓ (ofDetCommand c₁, M₁) (ofDetCommand c₂, M₂) ↔
      RobustDeclassification.WeakIndistinguishable Γ ℓ (c₁, M₁) (c₂, M₂) := by
  constructor
  · intro h t₀₁ t₀₂ ht₀₁ ht₀₂
    have ht₁ : TerminatingTrace (ofDetCommand c₁, M₁) (t₀₁.map ofDetEvent) :=
      terminatingTrace_ofDetCommand_iff.mpr ⟨t₀₁, ht₀₁, rfl⟩
    have ht₂ : TerminatingTrace (ofDetCommand c₂, M₂) (t₀₂.map ofDetEvent) :=
      terminatingTrace_ofDetCommand_iff.mpr ⟨t₀₂, ht₀₂, rfl⟩
    obtain ⟨t₂', ht₂', heq⟩ := (h ⟨_, ht₁⟩ ⟨_, ht₂⟩).1 _ ht₁
    obtain ⟨M₂', hex₂⟩ := ht₂
    obtain ⟨M₂'', hex₂'⟩ := ht₂'
    obtain ⟨rfl, _⟩ :=
      execution_unique_of_endorseFree (ofDetCommand_endorseFree c₂) hex₂' hex₂
    simpa [HighStutterEquiv, RobustDeclassification.HighStutterEquiv,
      observations_map_ofDetEvent] using heq
  · intro h ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
    obtain ⟨t₀₁, ht₀₁, rfl⟩ := terminatingTrace_ofDetCommand_iff.mp ht₁
    obtain ⟨t₀₂, ht₀₂, rfl⟩ := terminatingTrace_ofDetCommand_iff.mp ht₂
    constructor
    · intro t₁' ht₁'
      obtain ⟨t₀₁', ht₀₁', rfl⟩ := terminatingTrace_ofDetCommand_iff.mp ht₁'
      refine ⟨t₀₂.map ofDetEvent, ht₂, ?_⟩
      simpa [HighStutterEquiv, RobustDeclassification.HighStutterEquiv,
        observations_map_ofDetEvent] using h t₀₁' t₀₂ ht₀₁' ht₀₂
    · intro t₂' ht₂'
      obtain ⟨t₀₂', ht₀₂', rfl⟩ := terminatingTrace_ofDetCommand_iff.mp ht₂'
      refine ⟨t₀₁.map ofDetEvent, ht₁, ?_⟩
      simpa [HighStutterEquiv, RobustDeclassification.HighStutterEquiv,
        observations_map_ofDetEvent] using h t₀₁ t₀₂' ht₀₁ ht₀₂'

theorem strongIndistinguishable_ofDetCommand {L : Type*} [LE L] (Γ : Nat → L) (ℓ : L)
    (c₁ c₂ : RobustDeclassification.Command L) (M₁ M₂ : State) :
    StrongIndistinguishable Γ ℓ (ofDetCommand c₁, M₁) (ofDetCommand c₂, M₂) ↔
      RobustDeclassification.StrongIndistinguishable Γ ℓ (c₁, M₁) (c₂, M₂) := by
  have ht₁ : AlwaysTerminates (ofDetCommand c₁, M₁) ↔
      RobustDeclassification.Terminates (c₁, M₁) := by
    rw [← terminates_iff_alwaysTerminates_of_endorseFree (ofDetCommand_endorseFree c₁)]
    exact ⟨
      fun ⟨t, ht⟩ =>
        let ⟨t₀, ht₀, _⟩ := terminatingTrace_ofDetCommand_iff.mp ht
        ⟨t₀, ht₀⟩,
      fun ⟨t₀, ht₀⟩ =>
        ⟨t₀.map ofDetEvent, terminatingTrace_ofDetCommand_iff.mpr ⟨t₀, ht₀, rfl⟩⟩⟩
  have ht₂ : AlwaysTerminates (ofDetCommand c₂, M₂) ↔
      RobustDeclassification.Terminates (c₂, M₂) := by
    rw [← terminates_iff_alwaysTerminates_of_endorseFree (ofDetCommand_endorseFree c₂)]
    exact ⟨
      fun ⟨t, ht⟩ =>
        let ⟨t₀, ht₀, _⟩ := terminatingTrace_ofDetCommand_iff.mp ht
        ⟨t₀, ht₀⟩,
      fun ⟨t₀, ht₀⟩ =>
        ⟨t₀.map ofDetEvent, terminatingTrace_ofDetCommand_iff.mpr ⟨t₀, ht₀, rfl⟩⟩⟩
  simp only [StrongIndistinguishable, RobustDeclassification.StrongIndistinguishable,
    ht₁, ht₂, weakIndistinguishable_ofDetCommand]

/-- For lattice components `C, I : Type*` with `[Lattice C]`, `[OrderBot C]`, `[Lattice I]`,
`[OrderTop I]`, security policy `Γ : ℕ → C × I`, attacker point `A : C × I`, hole count
`n : ℕ`, and deterministic context `c : RobustDeclassification.Context (C × I) n`, embedding `c`
via `ofDetContext c` (translating each deterministic command and turning statement-level
`declassify(x, e, ℓ)` into `x := declassify(e, ℓ)` with no `endorse` expressions) makes
`qualifiedRobustness Γ A (ofDetContext c)` hold iff `c` satisfies robust declassification
`(RobustDeclassification.robustDeclassification Γ A).1 n c` (meaning fair-attack preservation of
weak indistinguishability on deterministic executions with at least one terminating trace for
both initial memories).

Source: derived here. -/
theorem qualifiedRobustness_ofDetContext {C I : Type*} [Lattice C] [OrderBot C]
    [Lattice I] [OrderTop I] (Γ : Nat → C × I) (A : C × I) {n : Nat}
    (c : RobustDeclassification.Context (C × I) n) :
    qualifiedRobustness Γ A (ofDetContext c) ↔
      (RobustDeclassification.robustDeclassification Γ A).1 n c := by
  rw [(RobustDeclassification.robustDeclassification Γ A).2 n c]
  constructor
  · intro h M₁ M₂ a a' ha ha' hs
    have hs' : StrongIndistinguishable Γ (readLevel A)
        (fill (ofDetContext c) a, M₁) (fill (ofDetContext c) a, M₂) := by
      rw [fill_ofDetContext]
      exact (strongIndistinguishable_ofDetCommand Γ (readLevel A) _ _ M₁ M₂).mpr hs
    have hw := h M₁ M₂ a a' ha ha' hs'
    rw [fill_ofDetContext] at hw
    exact (weakIndistinguishable_ofDetCommand Γ (readLevel A) _ _ M₁ M₂).mp hw
  · intro h M₁ M₂ a a' ha ha' hs
    rw [fill_ofDetContext] at hs ⊢
    have hs' := (strongIndistinguishable_ofDetCommand Γ (readLevel A) _ _ M₁ M₂).mp hs
    exact (weakIndistinguishable_ofDetCommand Γ (readLevel A) _ _ M₁ M₂).mpr
      (h M₁ M₂ a a' ha ha' hs')

end Cslib.Security.InformationFlow.QualifiedRobustness
