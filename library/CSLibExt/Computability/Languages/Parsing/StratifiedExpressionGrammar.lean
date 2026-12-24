/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Defs

/-!
# An unambiguous expression grammar and its abstract syntax

The stratified expression grammar over the numerals $n \in \mathbb{N}$ has the nonterminals $E$
(expressions), $T$ (terms) and $F$ (factors) and the productions

$$
E \to E + T \mid T, \qquad T \to T * F \mid F, \qquad F \to (E) \mid n.
$$

`ParseTree X` is the type of its parse trees from the nonterminal `X`, with one constructor per
production, and `ParseTree.yield` reads off the word of a parse tree. Abstract syntax trees
(`AST`) are numerals, sums and products; `ParseTree.toAST` sends the productions $E \to E + T$ and
$T \to T * F$ to sums and products, a parenthesized expression to the tree of the enclosed
expression, and passes through the unit productions. `AST.print` prints an abstract syntax tree
with minimal parentheses, and `ParsesTo w a` says that some parse tree from $E$ with yield `w` has
abstract syntax tree `a`.

## Main definitions

* `Token`, `Nonterminal`, `ParseTree`, `ParseTree.yield`: the grammar and its parse trees.
* `AST`, `ParseTree.toAST`: abstract syntax trees and the map from parse trees to them.
* `AST.print`, `ParsesTo`: printing with minimal parentheses, and parsing with $E$.

## Main results

* `unambiguous_precedence_parse_print`: every word has at most one parse tree from each
  nonterminal; under the map to abstract syntax trees, $*$ binds tighter than $+$ and both
  operators associate to the left, as in the words $2 + 3 * 4$ and $2 + 3 + 4$; and parsing the
  word that prints an abstract syntax tree with minimal parentheses gives back that tree.

Its parts are also stated on their own: `ParseTree.yield_injective` (unambiguity),
`parsesTo_yield_iff` (the yield of a parse tree from $E$ parses only to its abstract syntax tree)
and `parsesTo_print_iff` (printing, then parsing).

## Implementation notes

Mathlib's `ContextFreeGrammar` has a finite set of rules, while $F \to n$ is one production for
each numeral, so the parse trees are an inductive family indexed by the nonterminals, with one
constructor per production.

Unambiguity is proved with a recursive-descent parser that reads the word from its right end.
Read from the right, an $E$ is a $T$ followed by either nothing more or a $+$ and another $E$, a
$T$ is an $F$ followed by either nothing more or a $*$ and another $T$, and an $F$ is a numeral or
a closing parenthesis, an $E$ and an opening parenthesis; the next token always decides which
production applies. Given the reversed yield of a parse tree, the parser returns that tree
(`parseRev_yield`), so two parse trees from the same nonterminal with the same yield are equal.

## References

* [J. Prins, *Operator Precedence and Stratified Grammars*][prins2022precedence]
-/

@[expose] public section

namespace Cslib.Language.Parsing.StratifiedExpression

/-- **Tokens of arithmetic expressions.** A token is a numeral $n$, one for each natural number
$n$, the plus sign $+$, the times sign $*$, an opening parenthesis or a closing parenthesis.

Source: introduced here, for the terminals of the stratified grammar of [J. Prins, *Operator
Precedence and Stratified Grammars* (slide 6)][prins2022precedence]. -/
inductive Token where
  /-- The numeral $n$. -/
  | num (n : ℕ)
  /-- The plus sign $+$. -/
  | plus
  /-- The times sign $*$. -/
  | times
  /-- The opening parenthesis. -/
  | lparen
  /-- The closing parenthesis. -/
  | rparen
  deriving DecidableEq, Repr

/-- **Nonterminals of the stratified expression grammar.** The stratified expression grammar has
three nonterminals: $E$ (expressions), $T$ (terms) and $F$ (factors).

Source: introduced here, for the nonterminals of the stratified grammar of [J. Prins, *Operator
Precedence and Stratified Grammars* (slide 6)][prins2022precedence]. -/
inductive Nonterminal where
  /-- The nonterminal $E$ of expressions. -/
  | expr
  /-- The nonterminal $T$ of terms. -/
  | term
  /-- The nonterminal $F$ of factors. -/
  | factor
  deriving DecidableEq, Repr

/-- **Parse trees of the stratified expression grammar.** The stratified expression grammar over
the numerals $n \in \mathbb{N}$ has the nonterminals $E$, $T$ and $F$ and the productions

$$
E \to E + T \mid T, \qquad T \to T * F \mid F, \qquad F \to (E) \mid n,
$$

with one production $F \to n$ for each numeral $n$. A parse tree from a nonterminal $X$ consists of
a production with left side $X$ together with one parse tree from each nonterminal on the right
side of that production, in order.

Source: introduced here, for the syntax trees of the stratified grammar of [J. Prins, *Operator
Precedence and Stratified Grammars* (slide 6)][prins2022precedence]. -/
inductive ParseTree : Nonterminal → Type where
  /-- A node for the production $E \to E + T$. -/
  | exprPlus (left : ParseTree .expr) (right : ParseTree .term) : ParseTree .expr
  /-- A node for the production $E \to T$. -/
  | exprTerm (child : ParseTree .term) : ParseTree .expr
  /-- A node for the production $T \to T * F$. -/
  | termTimes (left : ParseTree .term) (right : ParseTree .factor) : ParseTree .term
  /-- A node for the production $T \to F$. -/
  | termFactor (child : ParseTree .factor) : ParseTree .term
  /-- A node for the production $F \to (E)$. -/
  | factorParen (child : ParseTree .expr) : ParseTree .factor
  /-- A leaf for the production $F \to n$, with its numeral $n$. -/
  | factorNum (n : ℕ) : ParseTree .factor

/-- **Yield of a parse tree.** Consider the stratified expression grammar, with nonterminals $E$,
$T$, $F$ and productions $E \to E + T \mid T$, $T \to T * F \mid F$ and $F \to (E) \mid n$, one
for each numeral $n \in \mathbb{N}$. The yield of a parse tree of this grammar is the word, a
finite list of tokens, defined by recursion: the yield of a node for $E \to E + T$ is
the yield of its first child, then $+$, then the yield of its second child; the yield of a node
for $T \to T * F$ is the yield of its first child, then $*$, then the yield of its second child;
the yield of a node for $F \to (E)$ is an opening parenthesis, then the yield of its child, then a
closing parenthesis; the yield of a node for $E \to T$ or $T \to F$ is the yield of its child; and
the yield of the leaf for $F \to n$ is the one-token word $n$.

Source: introduced here. -/
def ParseTree.yield : {X : Nonterminal} → ParseTree X → List Token
  | _, .exprPlus l r => l.yield ++ .plus :: r.yield
  | _, .exprTerm t => t.yield
  | _, .termTimes l r => l.yield ++ .times :: r.yield
  | _, .termFactor f => f.yield
  | _, .factorParen e => .lparen :: e.yield ++ [.rparen]
  | _, .factorNum n => [.num n]

/-- **Abstract syntax trees of arithmetic expressions.** An abstract syntax tree is a numeral $n$,
one for each natural number $n$, a sum $a \oplus b$ of two abstract syntax trees $a$ and $b$, or a
product $a \otimes b$ of two abstract syntax trees $a$ and $b$.

Source: introduced here, for the abstract syntax trees of [J. Prins, *Operator Precedence and
Stratified Grammars* (slide 9)][prins2022precedence]. -/
inductive AST where
  /-- The numeral $n$. -/
  | num (n : ℕ)
  /-- The sum $a \oplus b$. -/
  | add (a b : AST)
  /-- The product $a \otimes b$. -/
  | mul (a b : AST)
  deriving DecidableEq, Repr

/-- **Abstract syntax tree of a parse tree.** Consider the stratified expression grammar, with
nonterminals $E$, $T$, $F$ and productions $E \to E + T \mid T$, $T \to T * F \mid F$ and
$F \to (E) \mid n$, one for each numeral $n \in \mathbb{N}$, and abstract syntax trees, which are
numerals, sums and products. The abstract syntax tree of a parse tree of this grammar is defined by
recursion: a node for $E \to E + T$ maps to the sum
$a \oplus b$, and a node for $T \to T * F$ to the product $a \otimes b$, where $a$ and $b$ are the
abstract syntax trees of its first and second child; a node for $F \to (E)$, $E \to T$ or
$T \to F$ maps to the abstract syntax tree of its child; and the leaf for $F \to n$ maps to the
numeral $n$.

Source: introduced here, following the construction of abstract syntax trees in [J. Prins,
*Operator Precedence and Stratified Grammars* (slide 9)][prins2022precedence]. -/
def ParseTree.toAST : {X : Nonterminal} → ParseTree X → AST
  | _, .exprPlus l r => .add l.toAST r.toAST
  | _, .exprTerm t => t.toAST
  | _, .termTimes l r => .mul l.toAST r.toAST
  | _, .termFactor f => f.toAST
  | _, .factorParen e => e.toAST
  | _, .factorNum n => .num n

/-- **Printing with minimal parentheses.** The printed word of an abstract syntax tree is the word,
a finite list of tokens, defined by recursion: a numeral $n$ prints as the one-token word $n$; a
sum $a \oplus b$ prints as the printed word of $a$, then $+$, then the printed word of $b$,
enclosed in parentheses when $b$ is a sum; and a product $a \otimes b$ prints as the printed word
of $a$, enclosed in parentheses when $a$ is a sum, then $*$, then the printed word of $b$, enclosed
in parentheses when $b$ is a sum or a product. That is, a sum is parenthesized exactly when it is
an operand of a product or the right operand of a sum, a product exactly when it is the right
operand of a product, and a numeral never.

Source: introduced here. -/
def AST.print : AST → List Token
  | .num n => [.num n]
  | .add a b =>
    a.print ++ .plus :: (if b matches .add .. then .lparen :: b.print ++ [.rparen] else b.print)
  | .mul a b =>
    (if a matches .add .. then .lparen :: a.print ++ [.rparen] else a.print) ++
      .times :: (if b matches .num _ then b.print else .lparen :: b.print ++ [.rparen])

/-- **Parsing with $E$.** Consider the stratified expression grammar, with nonterminals $E$, $T$,
$F$ and productions $E \to E + T \mid T$, $T \to T * F \mid F$ and $F \to (E) \mid n$, one for
each numeral $n \in \mathbb{N}$. A word $w$, a finite list of tokens, parses to an abstract syntax
tree $a$ when some parse tree of this grammar from the nonterminal $E$ has yield $w$ and abstract
syntax tree $a$.

Source: introduced here. -/
def ParsesTo (w : List Token) (a : AST) : Prop :=
  ∃ p : ParseTree .expr, p.yield = w ∧ p.toAST = a

/-! ### Unambiguity through a parser that reads from the right -/

/-- Recursive descent over a reversed word, with fuel `n`: `parseRev n X w` parses a word from the
nonterminal `X` off the front of `w`, the reversal of a word read from its right end, and returns
the parse tree with the rest of `w`. -/
private def parseRev : ℕ → (X : Nonterminal) → List Token → Option (ParseTree X × List Token)
  | 0, _, _ => none
  | n + 1, .expr, w =>
    match parseRev n .term w with
    | some (t, .plus :: w') =>
      match parseRev n .expr w' with
      | some (e, w'') => some (.exprPlus e t, w'')
      | none => none
    | some (t, w') => some (.exprTerm t, w')
    | none => none
  | n + 1, .term, w =>
    match parseRev n .factor w with
    | some (f, .times :: w') =>
      match parseRev n .term w' with
      | some (t, w'') => some (.termTimes t f, w'')
      | none => none
    | some (f, w') => some (.termFactor f, w')
    | none => none
  | _ + 1, .factor, .num k :: w => some (.factorNum k, w)
  | n + 1, .factor, .rparen :: w =>
    match parseRev n .expr w with
    | some (e, .lparen :: w') => some (.factorParen e, w')
    | _ => none
  | _ + 1, .factor, _ => none

/-- The height of a parse tree, an upper bound for the fuel `parseRev` needs. -/
private def ParseTree.height : {X : Nonterminal} → ParseTree X → ℕ
  | _, .exprPlus l r => max l.height r.height + 1
  | _, .exprTerm t => t.height + 1
  | _, .termTimes l r => max l.height r.height + 1
  | _, .termFactor f => f.height + 1
  | _, .factorParen e => e.height + 1
  | _, .factorNum _ => 1

/-- The tokens that may come next, in the reversed word, after a word from each nonterminal:
`parseRev` stops after an `E` unless a `+` or a `*` comes next, and after a `T` unless a `*` comes
next. -/
private def FollowOK : Nonterminal → List Token → Prop
  | .expr, r => r.head? ≠ some .plus ∧ r.head? ≠ some .times
  | .term, r => r.head? ≠ some .times
  | .factor, _ => True

private theorem followOK_nil (X : Nonterminal) : FollowOK X [] := by
  cases X <;> simp [FollowOK]

/-- `parseRev` returns every parse tree from its reversed yield. -/
private theorem parseRev_yield {X : Nonterminal} (p : ParseTree X) :
    ∀ n, p.height < n → ∀ r, FollowOK X r →
      parseRev n X (p.yield.reverse ++ r) = some (p, r) := by
  induction p with
  | exprPlus l t ihl iht =>
    intro n hn r hr
    simp only [ParseTree.height] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ht := iht n (by omega) (.plus :: (l.yield.reverse ++ r)) (by simp [FollowOK])
    have hl := ihl n (by omega) r hr
    simp only [ParseTree.yield, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append, parseRev, ht, hl]
  | exprTerm t iht =>
    intro n hn r hr
    simp only [ParseTree.height] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ht := iht n (by omega) r hr.2
    simp only [ParseTree.yield, parseRev, ht]
    rcases r with _ | ⟨_ | _ | _ | _ | _, r⟩ <;> simp_all [FollowOK]
  | termTimes t f iht ihf =>
    intro n hn r hr
    simp only [ParseTree.height] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hf := ihf n (by omega) (.times :: (t.yield.reverse ++ r)) trivial
    have ht := iht n (by omega) r hr
    simp only [ParseTree.yield, List.reverse_append, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append, parseRev, hf, ht]
  | termFactor f ihf =>
    intro n hn r hr
    simp only [ParseTree.height] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hf := ihf n (by omega) r trivial
    simp only [ParseTree.yield, parseRev, hf]
    rcases r with _ | ⟨_ | _ | _ | _ | _, r⟩ <;> simp_all [FollowOK]
  | factorParen e ihe =>
    intro n hn r _
    simp only [ParseTree.height] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have he := ihe n (by omega) (.lparen :: r) (by simp [FollowOK])
    simp only [ParseTree.yield, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.append_assoc, List.cons_append, parseRev, he]
  | factorNum k =>
    intro n hn r _
    simp only [ParseTree.height] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [ParseTree.yield, List.reverse_singleton, List.singleton_append, parseRev]

-- Unambiguity: for each nonterminal, two parse trees with the same yield are equal.
theorem ParseTree.yield_injective (X : Nonterminal) :
    Function.Injective (ParseTree.yield (X := X)) := by
  intro p q h
  have hp := parseRev_yield p (max p.height q.height + 1) (by omega) [] (followOK_nil X)
  have hq := parseRev_yield q (max p.height q.height + 1) (by omega) [] (followOK_nil X)
  rw [h] at hp
  simpa using hp.symm.trans hq

-- The yield of a parse tree from `E` parses to the tree's abstract syntax tree and to nothing else.
theorem parsesTo_yield_iff (p : ParseTree .expr) (a : AST) :
    ParsesTo p.yield a ↔ a = p.toAST := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [ParseTree.yield_injective .expr hq]
  · rintro rfl
    exact ⟨p, rfl, rfl⟩

/-! ### Printing, then parsing -/

/-- Every abstract syntax tree `a` is the abstract syntax tree of a parse tree from `E` whose yield
is the printed word of `a`, of one from `T` whose yield is that word parenthesized when `a` is a
sum, and of one from `F` whose yield is that word parenthesized unless `a` is a numeral. -/
private theorem exists_parseTree_print (a : AST) :
    (∃ p : ParseTree .expr, p.yield = a.print ∧ p.toAST = a) ∧
    (∃ p : ParseTree .term,
      p.yield = (if a matches .add .. then .lparen :: a.print ++ [.rparen] else a.print) ∧
        p.toAST = a) ∧
    (∃ p : ParseTree .factor,
      p.yield = (if a matches .num _ then a.print else .lparen :: a.print ++ [.rparen]) ∧
        p.toAST = a) := by
  induction a with
  | num n =>
    exact ⟨⟨.exprTerm (.termFactor (.factorNum n)), rfl, rfl⟩,
      ⟨.termFactor (.factorNum n), rfl, rfl⟩, ⟨.factorNum n, rfl, rfl⟩⟩
  | add a b iha ihb =>
    obtain ⟨⟨p, hp, hp'⟩, -, -⟩ := iha
    obtain ⟨-, ⟨q, hq, hq'⟩, -⟩ := ihb
    refine ⟨⟨.exprPlus p q, ?_, ?_⟩, ⟨.termFactor (.factorParen (.exprPlus p q)), ?_, ?_⟩,
      ⟨.factorParen (.exprPlus p q), ?_, ?_⟩⟩ <;>
      cases b <;> simp_all [ParseTree.yield, ParseTree.toAST, AST.print]
  | mul a b iha ihb =>
    obtain ⟨-, ⟨p, hp, hp'⟩, -⟩ := iha
    obtain ⟨-, -, ⟨q, hq, hq'⟩⟩ := ihb
    refine ⟨⟨.exprTerm (.termTimes p q), ?_, ?_⟩, ⟨.termTimes p q, ?_, ?_⟩,
      ⟨.factorParen (.exprTerm (.termTimes p q)), ?_, ?_⟩⟩ <;>
      cases a <;> cases b <;> simp_all [ParseTree.yield, ParseTree.toAST, AST.print]

-- Printing an abstract syntax tree with minimal parentheses and parsing the word gives back the
-- tree, and nothing else.
theorem parsesTo_print_iff (a b : AST) : ParsesTo a.print b ↔ b = a := by
  obtain ⟨⟨p, hp, hp'⟩, -, -⟩ := exists_parseTree_print a
  rw [← hp, parsesTo_yield_iff, hp']

/-! ### Main result -/

/-- **Unambiguity, precedence and printing for the stratified expression grammar.** Consider the
stratified expression grammar with nonterminals $E$, $T$, $F$, tokens the numerals $n$ (one for
each $n \in \mathbb{N}$), $+$, $*$ and the two parentheses, and productions
$E \to E + T \mid T$, $T \to T * F \mid F$ and $F \to (E) \mid n$. Abstract syntax trees are
numerals, sums $a \oplus b$ and products $a \otimes b$. Write $w(p)$ for the yield of a parse tree
$p$, the word of tokens read off its leaves from left to right, and $\tau(p)$ for its abstract
syntax tree, which sends $E \to E + T$ to a sum, $T \to T * F$ to a product, $F \to (E)$ to the
tree of its $E$ and $F \to n$ to the numeral $n$, and passes through the unit productions. For
words $u$ and $v$, write $u + v$ and $u * v$ for the concatenation of $u$, the token $+$ or $*$,
and $v$. Say that a word parses only to an abstract syntax tree $a$ when some parse tree from $E$
with that yield has abstract syntax tree $a$ and every parse tree from $E$ with that yield has
abstract syntax tree $a$. Then:

1. (Unambiguity.) For each nonterminal $X$, two parse trees from $X$ with the same yield are
   equal.
2. (Precedence.) For parse trees $p$ from $E$, $q$ from $T$ and $r$ from $F$, the word
   $w(p) + w(q) * w(r)$ parses only to $\tau(p) \oplus (\tau(q) \otimes \tau(r))$; and for parse
   trees $p$ from $T$, $q$ from $F$ and $r$ from $T$, the word $w(p) * w(q) + w(r)$ parses only to
   $(\tau(p) \otimes \tau(q)) \oplus \tau(r)$.
3. (Left associativity.) For parse trees $p$ from $E$ and $q$, $r$ from $T$, the word
   $w(p) + w(q) + w(r)$ parses only to $(\tau(p) \oplus \tau(q)) \oplus \tau(r)$; and for parse
   trees $p$ from $T$ and $q$, $r$ from $F$, the word $w(p) * w(q) * w(r)$ parses only to
   $(\tau(p) \otimes \tau(q)) \otimes \tau(r)$.
4. (Examples.) The word $2 + 3 * 4$ parses only to $2 \oplus (3 \otimes 4)$, and the word
   $2 + 3 + 4$ parses only to $(2 \oplus 3) \oplus 4$.
5. (Printing and parsing.) For every abstract syntax tree $a$, the word that prints $a$ with
   minimal parentheses, where a sum is parenthesized exactly when it is an operand of a product or
   the right operand of a sum, a product exactly when it is the right operand of a product, and a
   numeral never, parses only to $a$.

Source: derived here, for the stratified grammar of [J. Prins, *Operator Precedence and Stratified
Grammars* (slides 3 and 6)][prins2022precedence], which illustrates left associativity with
$2 + 3 + 4$ and the precedence of $*$ over $+$ with $2 + 3 * 4$. -/
theorem unambiguous_precedence_parse_print :
    (∀ X : Nonterminal, Function.Injective (ParseTree.yield (X := X))) ∧
    (∀ (p : ParseTree .expr) (q : ParseTree .term) (r : ParseTree .factor) (a : AST),
      ParsesTo (p.yield ++ .plus :: (q.yield ++ .times :: r.yield)) a ↔
        a = .add p.toAST (.mul q.toAST r.toAST)) ∧
    (∀ (p : ParseTree .term) (q : ParseTree .factor) (r : ParseTree .term) (a : AST),
      ParsesTo (p.yield ++ .times :: (q.yield ++ .plus :: r.yield)) a ↔
        a = .add (.mul p.toAST q.toAST) r.toAST) ∧
    (∀ (p : ParseTree .expr) (q r : ParseTree .term) (a : AST),
      ParsesTo (p.yield ++ .plus :: (q.yield ++ .plus :: r.yield)) a ↔
        a = .add (.add p.toAST q.toAST) r.toAST) ∧
    (∀ (p : ParseTree .term) (q r : ParseTree .factor) (a : AST),
      ParsesTo (p.yield ++ .times :: (q.yield ++ .times :: r.yield)) a ↔
        a = .mul (.mul p.toAST q.toAST) r.toAST) ∧
    ((∀ a : AST, ParsesTo [.num 2, .plus, .num 3, .times, .num 4] a ↔
        a = .add (.num 2) (.mul (.num 3) (.num 4))) ∧
      ∀ a : AST, ParsesTo [.num 2, .plus, .num 3, .plus, .num 4] a ↔
        a = .add (.add (.num 2) (.num 3)) (.num 4)) ∧
    ∀ a b : AST, ParsesTo a.print b ↔ b = a := by
  refine ⟨ParseTree.yield_injective, fun p q r a => ?_, fun p q r a => ?_, fun p q r a => ?_,
    fun p q r a => ?_, ⟨fun a => ?_, fun a => ?_⟩, parsesTo_print_iff⟩
  · exact parsesTo_yield_iff (.exprPlus p (.termTimes q r)) a
  · simpa [ParseTree.yield, ParseTree.toAST] using
      parsesTo_yield_iff (.exprPlus (.exprTerm (.termTimes p q)) r) a
  · simpa [ParseTree.yield, ParseTree.toAST] using
      parsesTo_yield_iff (.exprPlus (.exprPlus p q) r) a
  · simpa [ParseTree.yield, ParseTree.toAST] using
      parsesTo_yield_iff (.exprTerm (.termTimes (.termTimes p q) r)) a
  · exact parsesTo_yield_iff
      (.exprPlus (.exprTerm (.termFactor (.factorNum 2)))
        (.termTimes (.termFactor (.factorNum 3)) (.factorNum 4))) a
  · exact parsesTo_yield_iff
      (.exprPlus (.exprPlus (.exprTerm (.termFactor (.factorNum 2))) (.termFactor (.factorNum 3)))
        (.termFactor (.factorNum 4))) a

end Cslib.Language.Parsing.StratifiedExpression
