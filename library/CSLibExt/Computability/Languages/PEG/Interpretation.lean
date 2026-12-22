/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ParsingExpressionGrammars

/-!
# The interpretation of a parsing expression grammar is a function

The interpretation `Cslib.PEG.Evaluates` of a parsing expression grammar relates an expression and
an input word to a step count and an outcome: a success `some y`, which consumes the word `y`, or
the failure `none`. For a grammar over a finite terminal alphabet, a success consumes a prefix of
the input, the interpretation is a partial function of the expression and the input, and an
expression that succeeds on an input without consuming any of it makes its repetition have no
outcome on that input (the $*$-loop condition).

## Main statements

* `Cslib.PEG.Grammar.interpretation_is_function`: the three properties.

## Implementation notes

* The first property is the second conjunct of `Cslib.PEG.parsingExpressionGrammars`, which the
  proof uses.
* The other two hold for any rule function and are proved by induction on derivations. For the
  second, two derivations of the same expression on the same input are compared rule by rule. For
  the third, the second shows that the body cannot fail on the input and that each of its
  iterations consumes nothing, so every derivation of the repetition contains a smaller one on the
  same input.

## References

* [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
  (§3.3)][ford2004parsing].
-/

public section

namespace Cslib.PEG

variable {T N : Type*} {rules : N → Expr T N}

private theorem evaluates_functional {e : Expr T N} {x : List T} {n₁ : Nat} {o₁ : Option (List T)}
    (h₁ : Evaluates rules e x n₁ o₁) :
    ∀ {n₂ : Nat} {o₂ : Option (List T)}, Evaluates rules e x n₂ o₂ → n₁ = n₂ ∧ o₁ = o₂ := by
  induction h₁ with
  | epsilon x => intro n₂ o₂ h₂; cases h₂; exact ⟨rfl, rfl⟩
  | terminalSuccess a x =>
    intro n₂ o₂ h₂
    cases h₂ with
    | terminalSuccess => exact ⟨rfl, rfl⟩
    | terminalFailure h => simp at h
  | terminalFailure h =>
    intro n₂ o₂ h₂
    cases h₂ with
    | terminalSuccess => simp at h
    | terminalFailure => exact ⟨rfl, rfl⟩
  | nonterminal _ ih =>
    intro n₂ o₂ h₂
    cases h₂ with
    | nonterminal h => obtain ⟨rfl, rfl⟩ := ih h; exact ⟨rfl, rfl⟩
  | @seqSuccess e₁ e₂ p q y n₁ n₂ _ _ ih₁ ih₂ =>
    intro m o h₂
    generalize hx : p ++ q ++ y = x at h₂
    cases h₂ with
    | @seqSuccess _ _ p' q' y' m₁ m₂ h₁' h₂' =>
      rw [← hx] at h₁'
      obtain ⟨rfl, hp⟩ := ih₁ h₁'
      cases hp
      have hq : q' ++ y' = q ++ y := by simpa using hx.symm
      rw [hq] at h₂'
      obtain ⟨rfl, hq'⟩ := ih₂ h₂'
      cases hq'
      exact ⟨rfl, rfl⟩
    | seqLeftFailure h =>
      rw [← hx] at h
      obtain ⟨_, h⟩ := ih₁ h
      cases h
    | @seqRightFailure _ _ p' y' m₁ m₂ h₁' h₂' =>
      rw [← hx] at h₁'
      obtain ⟨rfl, hp⟩ := ih₁ h₁'
      cases hp
      have hy : y' = q ++ y := by simpa using hx.symm
      rw [hy] at h₂'
      obtain ⟨_, h⟩ := ih₂ h₂'
      cases h
  | @seqLeftFailure e₁ e₂ x n _ ih =>
    intro m o h₂
    cases h₂ with
    | seqSuccess h₁' _ => obtain ⟨_, h⟩ := ih h₁'; cases h
    | seqLeftFailure h => obtain ⟨rfl, _⟩ := ih h; exact ⟨rfl, rfl⟩
    | seqRightFailure h₁' _ => obtain ⟨_, h⟩ := ih h₁'; cases h
  | @seqRightFailure e₁ e₂ p y n₁ n₂ _ _ ih₁ ih₂ =>
    intro m o h₂
    generalize hx : p ++ y = x at h₂
    cases h₂ with
    | @seqSuccess _ _ p' q' y' m₁ m₂ h₁' h₂' =>
      rw [← hx] at h₁'
      obtain ⟨rfl, hp⟩ := ih₁ h₁'
      cases hp
      have hy : q' ++ y' = y := by simpa using hx.symm
      rw [hy] at h₂'
      obtain ⟨_, h⟩ := ih₂ h₂'
      cases h
    | seqLeftFailure h =>
      rw [← hx] at h
      obtain ⟨_, h⟩ := ih₁ h
      cases h
    | @seqRightFailure _ _ p' y' m₁ m₂ h₁' h₂' =>
      rw [← hx] at h₁'
      obtain ⟨rfl, hp⟩ := ih₁ h₁'
      cases hp
      have hy : y' = y := by simpa using hx.symm
      rw [hy] at h₂'
      obtain ⟨rfl, _⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩
  | @choiceLeft e₁ e₂ p y n _ ih =>
    intro m o h₂
    generalize hx : p ++ y = x at h₂
    cases h₂ with
    | @choiceLeft _ _ p' y' m' h' =>
      rw [← hx] at h'
      obtain ⟨rfl, hp⟩ := ih h'
      cases hp
      exact ⟨rfl, rfl⟩
    | choiceRight h₁' _ =>
      rw [← hx] at h₁'
      obtain ⟨_, h⟩ := ih h₁'
      cases h
  | @choiceRight e₁ e₂ x n₁ n₂ o _ _ ih₁ ih₂ =>
    intro m o' h₂
    cases h₂ with
    | choiceLeft h' => obtain ⟨_, h⟩ := ih₁ h'; cases h
    | choiceRight h₁' h₂' =>
      obtain ⟨rfl, _⟩ := ih₁ h₁'
      obtain ⟨rfl, rfl⟩ := ih₂ h₂'
      exact ⟨rfl, rfl⟩
  | @starContinue e p q y n₁ n₂ _ _ ih₁ ih₂ =>
    intro m o h₂
    generalize hx : p ++ q ++ y = x at h₂
    cases h₂ with
    | @starContinue _ p' q' y' m₁ m₂ h₁' h₂' =>
      rw [← hx] at h₁'
      obtain ⟨rfl, hp⟩ := ih₁ h₁'
      cases hp
      have hq : q' ++ y' = q ++ y := by simpa using hx.symm
      rw [hq] at h₂'
      obtain ⟨rfl, hq'⟩ := ih₂ h₂'
      cases hq'
      exact ⟨rfl, rfl⟩
    | starStop h =>
      rw [← hx] at h
      obtain ⟨_, h⟩ := ih₁ h
      cases h
  | @starStop e x n _ ih =>
    intro m o h₂
    cases h₂ with
    | starContinue h₁' _ => obtain ⟨_, h⟩ := ih h₁'; cases h
    | starStop h => obtain ⟨rfl, _⟩ := ih h; exact ⟨rfl, rfl⟩
  | @notFailure e p y n _ ih =>
    intro m o h₂
    generalize hx : p ++ y = x at h₂
    cases h₂ with
    | @notFailure _ p' y' m' h' =>
      rw [← hx] at h'
      obtain ⟨rfl, _⟩ := ih h'
      exact ⟨rfl, rfl⟩
    | notSuccess h =>
      rw [← hx] at h
      obtain ⟨_, h⟩ := ih h
      cases h
  | @notSuccess e x n _ ih =>
    intro m o h₂
    cases h₂ with
    | notFailure h' => obtain ⟨_, h⟩ := ih h'; cases h
    | notSuccess h => obtain ⟨rfl, _⟩ := ih h; exact ⟨rfl, rfl⟩

private theorem not_evaluates_star {e : Expr T N} {x : List T} {n₁ : Nat}
    (h : Evaluates rules e x n₁ (some [])) :
    ∀ (n₂ : Nat) (o₂ : Option (List T)), ¬ Evaluates rules (.star e) x n₂ o₂ := by
  intro n₂ o₂ h₂
  generalize he : Expr.star e = e' at h₂
  generalize hx : x = x' at h₂
  induction h₂ generalizing x with
  | starContinue h₁' _ _ ih₂ =>
    cases he
    subst hx
    obtain ⟨_, hp⟩ := evaluates_functional h h₁'
    cases hp
    exact ih₂ (by simpa using h) rfl (by simp)
  | starStop h' =>
    cases he
    subst hx
    obtain ⟨_, hp⟩ := evaluates_functional h h'
    cases hp
  | _ => cases he

/-- **The interpretation of a parsing expression grammar is a function.** For a parsing expression
grammar `g` over a finite terminal alphabet, write $(e, x) \Rightarrow (n, o)$ when
`Evaluates g.rules e x n o` holds: in `g`, the expression $e$ on the input word $x$ has a
derivation with step count $n$ and outcome $o$, which is either a success that consumes a word $y$
(`o = some y`) or a failure (`o = none`).

1. If $(e, x) \Rightarrow (n, y)$ for a success that consumes $y$, then $y$ is a prefix of $x$:
   $x = y z$ for some word $z$.
2. If $(e, x) \Rightarrow (n_1, o_1)$ and $(e, x) \Rightarrow (n_2, o_2)$, then $n_1 = n_2$ and
   $o_1 = o_2$: the relation is a partial function.
3. ($*$-loop condition.) If $(e, x) \Rightarrow (n_1, \varepsilon)$, a success that consumes
   nothing, then $e^*$ does not handle $x$: there are no $n_2$ and $o_2$ with
   $(e^*, x) \Rightarrow (n_2, o_2)$.

Source: [B. Ford, *Parsing Expression Grammars: A Recognition-Based Syntactic Foundation*
(§3.3)][ford2004parsing], the three theorems after the definition of the relation, each proved
there by induction on step counts. -/
theorem Grammar.interpretation_is_function [Finite T] (g : Grammar T) :
    (∀ (e : Expr T g.NT) (x : List T) (n : Nat) (y : List T),
      Evaluates g.rules e x n (some y) → ∃ z : List T, x = y ++ z) ∧
    (∀ (e : Expr T g.NT) (x : List T) (n₁ n₂ : Nat) (o₁ o₂ : Option (List T)),
      Evaluates g.rules e x n₁ o₁ → Evaluates g.rules e x n₂ o₂ → n₁ = n₂ ∧ o₁ = o₂) ∧
    ∀ (e : Expr T g.NT) (x : List T) (n₁ : Nat),
      Evaluates g.rules e x n₁ (some []) →
        ∀ (n₂ : Nat) (o₂ : Option (List T)), ¬ Evaluates g.rules (.star e) x n₂ o₂ :=
  ⟨(parsingExpressionGrammars T g).2.1, fun _ _ _ _ _ _ h₁ h₂ => evaluates_functional h₁ h₂,
    fun _ _ _ h => not_evaluates_star h⟩

end Cslib.PEG
