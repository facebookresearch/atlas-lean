/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.PEG.Syntax

/-!
# Big-step interpretation of parsing expression grammars

The interpretation is inductive: only finite derivations yield an outcome. Each
rule charges one step in addition to the steps charged by its evaluated premises.
A successful result records the consumed prefix, not the remaining suffix;
failure is a separate outcome, not the absence of a derivation.

## References

* Bryan Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*,
  Proceedings of POPL 2004, pp. 111–122, §3.3, definition of the interpretation
  relation (rules 1–13), <https://bford.info/pub/lang/peg.pdf>.
-/

public section

namespace Cslib.PEG

variable {T N : Type*}

/-- **Interpretation of a parsing expression grammar.** For terminal and nonterminal types `T`
and `N`, a rule function `rules`, an expression `e`, and an input word `x`,
`Evaluates rules e x n o` is the least relation given by Ford's thirteen rules.
A success `o = some p` consumes the prefix
`p` of `x`; `o = none` is explicit failure. With no finite derivation, neither outcome holds.
Each rule adds one to the sum of the step counts of the premises it evaluates. A terminal
fails if the input is empty or its first terminal differs. Nonterminals evaluate their rule
bodies. Sequence passes the unconsumed suffix to the second operand only on first-operand
success. Choice tries its right operand on the original input only on explicit left failure.
Repetition passes the suffix to another repetition on success and stops with empty consumption
on failure, without a special rule for an empty match. The not-predicate inverts success and
failure and consumes nothing on success. No finiteness or termination hypothesis is needed
for the judgment itself. Source: Bryan Ford, POPL 2004, §3.3, rules 1–13. -/
inductive Evaluates (rules : N → Expr T N) : Expr T N → List T → Nat → Option (List T) → Prop
  /-- **Empty succeeds.** Match the empty prefix of any input in one step. -/
  | epsilon (x : List T) : Evaluates rules .epsilon x 1 (some [])
  /-- **Terminal succeeds.** Consume exactly the first symbol when it equals `a`, in one step. -/
  | terminalSuccess (a : T) (x : List T) : Evaluates rules (.terminal a) (a :: x) 1 (some [a])
  /-- **Terminal fails.** Fail in one step on empty input or a first symbol different from `a`. -/
  | terminalFailure {a : T} {x : List T} (h : x.head? ≠ some a) :
      Evaluates rules (.terminal a) x 1 none
  /-- **Nonterminal.** Evaluate its rule on the same input for the same outcome, adding one step. -/
  | nonterminal {A : N} {x : List T} {n : Nat} {o : Option (List T)}
      (h : Evaluates rules (rules A) x n o) : Evaluates rules (.nonterminal A) x (n + 1) o
  /-- **Sequence succeeds.** Match both prefixes in order, evaluating the right on the suffix. -/
  | seqSuccess {e₁ e₂ : Expr T N} {p q y : List T} {n₁ n₂ : Nat}
      (h₁ : Evaluates rules e₁ (p ++ q ++ y) n₁ (some p))
      (h₂ : Evaluates rules e₂ (q ++ y) n₂ (some q)) :
      Evaluates rules (.seq e₁ e₂) (p ++ q ++ y) (n₁ + n₂ + 1) (some (p ++ q))
  /-- **Sequence fails on the left.** Fail without evaluating the right operand. -/
  | seqLeftFailure {e₁ e₂ : Expr T N} {x : List T} {n : Nat} (h : Evaluates rules e₁ x n none) :
      Evaluates rules (.seq e₁ e₂) x (n + 1) none
  /-- **Sequence fails on the right.** The left matched `p`, but the right failed on the suffix. -/
  | seqRightFailure {e₁ e₂ : Expr T N} {p y : List T} {n₁ n₂ : Nat}
      (h₁ : Evaluates rules e₁ (p ++ y) n₁ (some p)) (h₂ : Evaluates rules e₂ y n₂ none) :
      Evaluates rules (.seq e₁ e₂) (p ++ y) (n₁ + n₂ + 1) none
  /-- **Choice takes the left.** Return the left match without evaluating the right operand. -/
  | choiceLeft {e₁ e₂ : Expr T N} {p y : List T} {n : Nat}
      (h : Evaluates rules e₁ (p ++ y) n (some p)) :
      Evaluates rules (.choice e₁ e₂) (p ++ y) (n + 1) (some p)
  /-- **Choice retries on failure.** Evaluate the right on the original input after left failure. -/
  | choiceRight {e₁ e₂ : Expr T N} {x : List T} {n₁ n₂ : Nat} {o : Option (List T)}
      (h₁ : Evaluates rules e₁ x n₁ none) (h₂ : Evaluates rules e₂ x n₂ o) :
      Evaluates rules (.choice e₁ e₂) x (n₁ + n₂ + 1) o
  /-- **Repetition continues.** Append a match of the repetition on the remaining suffix. -/
  | starContinue {e : Expr T N} {p q y : List T} {n₁ n₂ : Nat}
      (h₁ : Evaluates rules e (p ++ q ++ y) n₁ (some p))
      (h₂ : Evaluates rules (.star e) (q ++ y) n₂ (some q)) :
      Evaluates rules (.star e) (p ++ q ++ y) (n₁ + n₂ + 1) (some (p ++ q))
  /-- **Repetition stops.** Match the empty prefix when the body fails, adding one step. -/
  | starStop {e : Expr T N} {x : List T} {n : Nat} (h : Evaluates rules e x n none) :
      Evaluates rules (.star e) x (n + 1) (some [])
  /-- **Not-predicate fails.** Fail when the operand matches a prefix, adding one step. -/
  | notFailure {e : Expr T N} {p y : List T} {n : Nat} (h : Evaluates rules e (p ++ y) n (some p)) :
      Evaluates rules (.not e) (p ++ y) (n + 1) none
  /-- **Not-predicate succeeds.** Match the empty prefix when the operand fails, adding one step. -/
  | notSuccess {e : Expr T N} {x : List T} {n : Nat} (h : Evaluates rules e x n none) :
      Evaluates rules (.not e) x (n + 1) (some [])

end Cslib.PEG
