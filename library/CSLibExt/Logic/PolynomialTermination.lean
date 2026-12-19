/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebrasDefs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Primrec.List
public import Mathlib.ModelTheory.Syntax
public import MathlibExt.Logic.TermRewritingSystems

/-!
# Linear and polynomial termination of term rewriting systems

This file defines:

- an encoding of finite term rewriting systems over finite signatures (`EncodedTRS`), equipped with
  a `Primcodable` instance and decoded into first-order terms over `FirstOrder.Language` with
  variables in `ℕ`, validated by `FirstOrder.Language.TermRewritingWanted.termRewritingSemantics`;
- linear interpretations over `ℕ` (`LinearInterpretationNat`), assigning to each $k$-ary symbol a
  strictly monotone affine function $f_0 + f_1 x_1 + \dots + f_k x_k$ with $f_0 \in \mathbb{N}$ and
  $f_1, \dots, f_k \in \mathbb{N}_{\ge 1}$;
- polynomial interpretations over `ℕ` (`PolynomialInterpretationNat`), assigning to each $k$-ary
  symbol a polynomial in $\mathbb{Z}[x_1, \dots, x_k]$ mapping $\mathbb{N}^k$ to $\mathbb{N}$ that
  is strictly monotone in every argument for the standard order on $\mathbb{N}$;
- strictly monotone polynomial interpretations over an ordered commutative ring $D$
  (`PolynomialInterpretationOver`, used for $D \in \{\mathbb{Q}, \mathbb{R}\}$), consisting of a
  positive step $\delta \in D$ and polynomials in $D[x_1, \dots, x_k]$ mapping $D_{\ge 0}^k$ into
  $D_{\ge 0}$ that are strictly monotone in every argument for $x >_\delta y \iff x - y \ge \delta$.

## References

- [F. Mitterwallner, A. Middeldorp and R. Thiemann, *Linear Termination over $\mathbb{N}$ is
  Undecidable*, arXiv:2307.14805v1 (§2, p. 3; §3, p. 4)][mitterwallner2023linear]
- [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and Real
  Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definitions 2.1,
  2.2, 2.4, 2.7 and 2.8, pp. 4–5)][neurauter2014polynomial]
-/

@[expose] public section

namespace MathlibExt.Logic.PolynomialTermination

open FirstOrder FirstOrder.Language

universe u v w

/-! ### Encoded finite signatures and term rewriting systems -/

/-- **First-order language of a finite arity list.** Given a finite list $a = (a_0, \dots,
a_{m-1})$ of natural numbers, the first-order language with no relation symbols whose $k$-ary
function symbols are the indices $i \in \{0, \dots, m - 1\}$ with $a_i = k$. When $a$ is empty
($m = 0$), the language has no function symbols of any arity. -/
abbrev sigLanguage (arities : List ℕ) : FirstOrder.Language.{0, 0} :=
  MetaMathlibExt.Complexity.NPComplete.UnificationForFinitelyPresentedAlgebras.lang arities

/-- **Postfix stack step for decoding terms.** Given an arity list $a = (a_0, \dots, a_{m-1})$, a
stack of already-decoded first-order terms over the language of $a$ with variables in $\mathbb{N}$,
and one token in $\mathbb{N} \oplus \mathbb{N}$: a left token $x$ pushes the variable $x$; a right
token $s$ returns `none` when $s \ge m$ or the stack has fewer than $k = a_s$ terms, and otherwise
pops the top $k$ terms (taking the deepest popped term as argument $0$ and the topmost as argument
$k - 1$) and pushes the application of symbol $s$ to those $k$ arguments. For a nullary symbol
($k = 0$), zero terms are popped and the constant term is pushed. -/
def decodeTermStep (arities : List ℕ) (st : List ((sigLanguage arities).Term ℕ))
    (tok : ℕ ⊕ ℕ) : Option (List ((sigLanguage arities).Term ℕ)) :=
  match tok with
  | .inl x => some (.var x :: st)
  | .inr s =>
    if h : s < arities.length then
      let k := arities[s]
      if hk : k ≤ st.length then
        let argsList := (st.take k).reverse
        let args : Fin k → (sigLanguage arities).Term ℕ := fun i =>
          argsList[i.val]'(by
            have hlen : argsList.length = k := by
              simp [argsList, List.length_take, hk]
            omega)
        some (.func (⟨⟨s, h⟩, rfl⟩ : (sigLanguage arities).Functions k) args :: st.drop k)
      else
        none
    else
      none

/-- **Postfix decoding of a first-order term.** Given an arity list $a$ and a finite token list
over $\mathbb{N} \oplus \mathbb{N}$, fold the postfix stack step from left to right starting from
the empty stack, returning the resulting term over the language of $a$ with variables in
$\mathbb{N}$ when every step succeeds and the final stack has length $1$, and returning `none`
otherwise (including on the empty token list, out-of-range symbol indices, stack underflow, or
leftover stack entries). -/
def decodeTerm (arities : List ℕ) (toks : List (ℕ ⊕ ℕ)) :
    Option ((sigLanguage arities).Term ℕ) :=
  match toks.foldlM (decodeTermStep arities) [] with
  | some [t] => some t
  | _ => none

/-- **Postfix encoding of a first-order term.** For an arity list $a$ and a first-order term $t$
over the language of $a$ with variables in $\mathbb{N}$, encode a variable $x$ as the singleton
list with left token $x$, and encode an application $f(t_0, \dots, t_{k-1})$ by concatenating the
encodings of $t_0, \dots, t_{k-1}$ in order followed by the right token giving the index of $f$ in
$a$. For a nullary symbol ($k = 0$), the result is the singleton list of that right token. -/
def encodeTerm {arities : List ℕ} : (sigLanguage arities).Term ℕ → List (ℕ ⊕ ℕ)
  | .var x => [.inl x]
  | .func f ts =>
    ((List.finRange _).flatMap fun i => encodeTerm (ts i)) ++ [.inr f.1.1]

private theorem foldlM_flatMap_cons {α β γ : Type*} {step : List γ → β → Option (List γ)}
    {enc : α → List β} {val : α → γ}
    (hstep : ∀ a st, (enc a).foldlM step st = some (val a :: st)) :
    ∀ (l : List α) (st : List γ),
      (l.flatMap enc).foldlM step st = some (l.reverse.map val ++ st)
  | [], st => by simp
  | a :: l, st => by
    simp [List.flatMap_cons, List.foldlM_append, hstep a st, foldlM_flatMap_cons hstep l,
      List.reverse_cons, List.append_assoc]

private theorem foldlM_decodeTermStep_encodeTerm {arities : List ℕ}
    (t : (sigLanguage arities).Term ℕ) :
    ∀ st : List ((sigLanguage arities).Term ℕ),
      (encodeTerm t).foldlM (decodeTermStep arities) st = some (t :: st) := by
  induction t using FirstOrder.Language.Term.rec with
  | var x =>
    intro st
    rfl
  | @func k f ts ih =>
    rcases f with ⟨⟨s, hs⟩, hEq⟩
    change arities[s] = k at hEq
    cases hEq
    intro st
    let f' : (sigLanguage arities).Functions arities[s] := ⟨⟨s, hs⟩, rfl⟩
    have hflat := foldlM_flatMap_cons (step := decodeTermStep arities)
      (enc := fun i : Fin arities[s] => encodeTerm (ts i)) (val := ts)
      (fun i st' => ih i st') (List.finRange arities[s]) st
    have hlen : ((List.finRange arities[s]).reverse.map ts).length = arities[s] := by
      simp
    have hk : arities[s] ≤ (((List.finRange arities[s]).reverse.map ts) ++ st).length := by
      simp
    change (((List.finRange arities[s]).flatMap fun i => encodeTerm (ts i)) ++ [Sum.inr s]).foldlM
      (decodeTermStep arities) st = some (.func f' ts :: st)
    rw [List.foldlM_append, hflat]
    simp only [Option.bind_eq_bind, Option.bind_some, List.foldlM_cons, List.foldlM_nil,
      decodeTermStep, hs, ↓reduceDIte, hk, List.take_left' hlen, List.drop_left' hlen,
      Option.pure_def, f']
    congr 3
    funext i
    simp

/-- **Postfix decoding inverts postfix encoding.** For every finite arity list $a$ and every
first-order term $t$ over the language of $a$ with variables in $\mathbb{N}$, decoding the postfix
encoding of $t$ recovers `some t`. -/
theorem decodeTerm_encodeTerm {arities : List ℕ} (t : (sigLanguage arities).Term ℕ) :
    decodeTerm arities (encodeTerm t) = some t := by
  simp [decodeTerm, foldlM_decodeTermStep_encodeTerm]

/-- **Encoded finite term rewriting system.** A finite signature given by the list $a = (a_0,
\dots, a_{m-1})$ of arities of its function symbols $0, \dots, m - 1$, together with a finite list
of encoded rewrite rules $(\ell, r)$, where each side is a postfix token list in $\mathbb{N} \oplus
\mathbb{N}$. -/
structure EncodedTRS where
  /-- The list of arities of the function symbols in the finite signature. -/
  arities : List ℕ
  /-- The finite list of encoded rewrite rules `(l, r)`. -/
  rules : List (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ))

/-- **Bijection between encoded finite TRSs and pairs of lists.** Identifies an encoded finite term
rewriting system with its underlying pair `(arities, rules)` in
$\mathrm{List}\,\mathbb{N} \times \mathrm{List}(\mathrm{List}(\mathbb{N} \oplus \mathbb{N}) \times
\mathrm{List}(\mathbb{N} \oplus \mathbb{N}))$. -/
def EncodedTRS.equivProd :
    EncodedTRS ≃ List ℕ × List (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ)) where
  toFun E := (E.arities, E.rules)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Primitive-recursive encoding of finite term rewriting systems.** The `Primcodable` instance
on `EncodedTRS` transported from `List ℕ × List (List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ))` along
`EncodedTRS.equivProd`. -/
instance EncodedTRS.instPrimcodable : Primcodable EncodedTRS :=
  Primcodable.ofEquiv _ EncodedTRS.equivProd

/-- **Language of an encoded finite TRS.** The first-order language with no relation symbols
determined by the arity list of an encoded finite term rewriting system. -/
abbrev EncodedTRS.language (E : EncodedTRS) : FirstOrder.Language.{0, 0} :=
  sigLanguage E.arities

/-- **Decoded rule list of an encoded finite TRS.** Decodes both sides of every entry of the rule
list of $E$ using postfix term decoding over the arity list of $E$, returning `none` if any rule
contains an invalid term encoding. -/
def EncodedTRS.decodeRules (E : EncodedTRS) :
    Option (List (E.language.Term ℕ × E.language.Term ℕ)) :=
  E.rules.mapM fun p =>
    match decodeTerm E.arities p.1, decodeTerm E.arities p.2 with
    | some l, some r => some (l, r)
    | _, _ => none

/-- **Decoded rule set of an encoded finite TRS.** The finite set of decoded term pairs $(\ell, r)$
appearing in the decoded rule list of $E$, or the empty set when decoding fails (`none`). -/
def EncodedTRS.ruleSet (E : EncodedTRS) : Set (E.language.Term ℕ × E.language.Term ℕ) :=
  match E.decodeRules with
  | some rs => { p | p ∈ rs }
  | none => ∅

/-- **Validity of an encoded finite TRS.** An encoded finite term rewriting system $E$ is valid
when every entry of its rule list decodes to a pair of terms over the language of $E$ and the
resulting rule set is a legal term rewriting system in the sense of
`FirstOrder.Language.TermRewritingWanted.termRewritingSemantics`: no left-hand side is a variable
and every variable occurring on a right-hand side also occurs on the corresponding left-hand side.
An empty rule list is valid (even over the empty signature). -/
def EncodedTRS.IsValid (E : EncodedTRS) : Prop :=
  E.decodeRules.isSome ∧
    (FirstOrder.Language.TermRewritingWanted.termRewritingSemantics E.language ℕ).isSystem
      E.ruleSet

/-! ### Linear interpretations over the natural numbers -/

/-- **Linear interpretation over the natural numbers.** For a first-order language $L$, a linear
interpretation over $\mathbb{N}$ assigns to each $k$-ary function symbol $f$ a constant term
$f_0 \in \mathbb{N}$ and coefficients $f_1, \dots, f_k \in \mathbb{N}_{\ge 1}$, representing the
strictly monotone linear function $f_{\mathbb{N}}(x_1, \dots, x_k) = f_0 + f_1 x_1 + \dots +
f_k x_k$. For a nullary symbol ($k = 0$), the coefficient condition is vacuous and $f_{\mathbb{N}}$
is the constant $f_0 \in \mathbb{N}$. Relation symbols of $L$ are unused.

Source: [F. Mitterwallner, A. Middeldorp and R. Thiemann, *Linear Termination over $\mathbb{N}$ is
Undecidable*, arXiv:2307.14805v1 (§2, proof of Theorem 5, p. 3)][mitterwallner2023linear]. -/
structure LinearInterpretationNat (L : FirstOrder.Language.{u, v}) where
  /-- Constant term $f_0 \in \mathbb{N}$ for each function symbol $f$. -/
  const : ∀ {k : ℕ}, L.Functions k → ℕ
  /-- Coefficients $f_1, \dots, f_k$ for each $k$-ary function symbol $f$. -/
  coeff : ∀ {k : ℕ}, L.Functions k → Fin k → ℕ
  /-- Strict monotonicity: every coefficient $f_i$ is at least $1$. -/
  coeff_pos : ∀ {k : ℕ} (f : L.Functions k) (i : Fin k), 1 ≤ coeff f i

/-- **Term evaluation under a linear interpretation over `ℕ`.** Evaluates a term $t$ over $L$ and
variables $V$ at an assignment $\alpha : V \to \mathbb{N}$ by setting $[\alpha]_I(x) = \alpha(x)$
and $[\alpha]_I(f(t_1, \dots, t_k)) = f_0 + \sum_{i=1}^k f_i [\alpha]_I(t_i)$.

Source: [F. Mitterwallner, A. Middeldorp and R. Thiemann, *Linear Termination over $\mathbb{N}$ is
Undecidable*, arXiv:2307.14805v1 (§2, proof of Theorem 5, p. 3)][mitterwallner2023linear]. -/
def LinearInterpretationNat.evalTerm {L : FirstOrder.Language.{u, v}} {V : Type w}
    (I : LinearInterpretationNat L) (α : V → ℕ) : L.Term V → ℕ
  | .var x => α x
  | .func f ts => I.const f + ∑ i, I.coeff f i * I.evalTerm α (ts i)

/-- **Compatibility of a linear interpretation over `ℕ` with a rule set.** A linear interpretation
$I$ over $\mathbb{N}$ proves termination of (is compatible with) a rule set $R$ when
$[\alpha]_I(\ell) > [\alpha]_I(r)$ for every rule $(\ell, r) \in R$ and every assignment
$\alpha : V \to \mathbb{N}$. For $R = \emptyset$ this holds vacuously.

Source: [F. Mitterwallner, A. Middeldorp and R. Thiemann, *Linear Termination over $\mathbb{N}$ is
Undecidable*, arXiv:2307.14805v1 (§2, Theorem 5, p. 3)][mitterwallner2023linear]. -/
def LinearInterpretationNat.Compatible {L : FirstOrder.Language.{u, v}} {V : Type w}
    (I : LinearInterpretationNat L) (R : Set (L.Term V × L.Term V)) : Prop :=
  ∀ l r, (l, r) ∈ R → ∀ α : V → ℕ, I.evalTerm α r < I.evalTerm α l

/-- **Linear termination over `ℕ`.** A rule set $R$ over $L$ and variables $V$ can be proved
terminating by a linear interpretation over $\mathbb{N}$ when there exists a linear interpretation
over $\mathbb{N}$ compatible with $R$.

Source: [F. Mitterwallner, A. Middeldorp and R. Thiemann, *Linear Termination over $\mathbb{N}$ is
Undecidable*, arXiv:2307.14805v1 (§2, Theorem 5 and Corollary 6, p. 3)][mitterwallner2023linear].
-/
def LinearTerminatingNat {L : FirstOrder.Language.{u, v}} {V : Type w}
    (R : Set (L.Term V × L.Term V)) : Prop :=
  ∃ I : LinearInterpretationNat L, I.Compatible R

/-! ### Polynomial interpretations over the natural numbers -/

/-- **Polynomial interpretation over the natural numbers.** For a first-order language $L$, a
polynomial interpretation over $\mathbb{N}$ assigns to each $k$-ary function symbol $f$ a
polynomial $f_{\mathbb{N}} \in \mathbb{Z}[x_1, \dots, x_k]$ with integer coefficients that is
well-defined over $\mathbb{N}$ ($f_{\mathbb{N}}(x_1, \dots, x_k) \ge 0$ for all $x_1, \dots, x_k
\in \mathbb{N}$) and strictly monotone in every argument with respect to the standard order on
$\mathbb{N}$. For a nullary symbol ($k = 0$), strict monotonicity is vacuous and well-definedness
requires a nonnegative constant. Relation symbols of $L$ are unused.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definition 2.4,
p. 4)][neurauter2014polynomial]. -/
structure PolynomialInterpretationNat (L : FirstOrder.Language.{u, v}) where
  /-- Polynomial $f_{\mathbb{N}} \in \mathbb{Z}[x_1, \dots, x_k]$ for each $k$-ary symbol $f$. -/
  poly : ∀ {k : ℕ}, L.Functions k → MvPolynomial (Fin k) ℤ
  /-- Well-definedness: $f_{\mathbb{N}}$ maps $\mathbb{N}^k$ into $\mathbb{N}$ (nonnegative in
  $\mathbb{Z}$). -/
  well_defined : ∀ {k : ℕ} (f : L.Functions k) (x : Fin k → ℕ),
    0 ≤ MvPolynomial.eval (fun i => (x i : ℤ)) (poly f)
  /-- Strict monotonicity in every argument with respect to the standard order on $\mathbb{N}$. -/
  strict_mono : ∀ {k : ℕ} (f : L.Functions k) (x : Fin k → ℕ) (i : Fin k) (b : ℕ),
    b < x i →
    MvPolynomial.eval (fun j => (Function.update x i b j : ℤ)) (poly f) <
      MvPolynomial.eval (fun j => (x j : ℤ)) (poly f)

/-- **Term evaluation under a polynomial interpretation over `ℕ`.** Evaluates a term $t$ over $L$
and variables $V$ at an assignment $\alpha : V \to \mathbb{N}$ by setting $[\alpha]_I(x) =
\alpha(x)$ (as an integer) and $[\alpha]_I(f(t_1, \dots, t_k)) = f_{\mathbb{N}}([\alpha]_I(t_1),
\dots, [\alpha]_I(t_k))$. The value is always a nonnegative integer, so it agrees with evaluation
in the induced $\mathbb{N}$-algebra.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definitions 2.1
and 2.4, p. 4)][neurauter2014polynomial]. -/
noncomputable def PolynomialInterpretationNat.evalTerm {L : FirstOrder.Language.{u, v}} {V : Type w}
    (I : PolynomialInterpretationNat L) (α : V → ℕ) : L.Term V → ℤ
  | .var x => (α x : ℤ)
  | .func f ts => MvPolynomial.eval (fun i => I.evalTerm α (ts i)) (I.poly f)

/-- **Term evaluations under a polynomial interpretation over `ℕ` are nonnegative.** For every
polynomial interpretation $I$ over $\mathbb{N}$ of a signature $L$, every variable assignment
$\alpha : V \to \mathbb{N}$, and every term $t$ over $L$ and $V$, the integer evaluation
$[\alpha]_I(t)$ is nonnegative.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definition 2.4,
p. 4)][neurauter2014polynomial]. -/
theorem PolynomialInterpretationNat.evalTerm_nonneg {L : FirstOrder.Language.{u, v}} {V : Type w}
    (I : PolynomialInterpretationNat L) (α : V → ℕ) (t : L.Term V) :
    0 ≤ I.evalTerm α t := by
  induction t using FirstOrder.Language.Term.rec with
  | var x => exact Int.natCast_nonneg (α x)
  | func f ts ih =>
    have hfun : (fun i => I.evalTerm α (ts i)) = fun i => ((I.evalTerm α (ts i)).toNat : ℤ) := by
      funext i
      exact (Int.toNat_of_nonneg (ih i)).symm
    rw [evalTerm, hfun]
    exact I.well_defined f (fun i => (I.evalTerm α (ts i)).toNat)

/-- **Compatibility of a polynomial interpretation over `ℕ` with a rule set.** A polynomial
interpretation $I$ over $\mathbb{N}$ is compatible with a rule set $R$ when
$[\alpha]_I(\ell) > [\alpha]_I(r)$ for every rule $(\ell, r) \in R$ and every assignment
$\alpha : V \to \mathbb{N}$. For $R = \emptyset$ this holds vacuously.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definitions 2.2
and 2.4, p. 4)][neurauter2014polynomial]. -/
def PolynomialInterpretationNat.Compatible {L : FirstOrder.Language.{u, v}} {V : Type w}
    (I : PolynomialInterpretationNat L) (R : Set (L.Term V × L.Term V)) : Prop :=
  ∀ l r, (l, r) ∈ R → ∀ α : V → ℕ, I.evalTerm α r < I.evalTerm α l

/-- **Polynomial termination over `ℕ`.** A rule set $R$ over $L$ and variables $V$ is polynomially
terminating over $\mathbb{N}$ when there exists a polynomial interpretation over $\mathbb{N}$
compatible with $R$.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definition 2.4,
p. 4)][neurauter2014polynomial]. -/
def PolyTerminatingNat {L : FirstOrder.Language.{u, v}} {V : Type w}
    (R : Set (L.Term V × L.Term V)) : Prop :=
  ∃ I : PolynomialInterpretationNat L, I.Compatible R

/-! ### Polynomial interpretations over ordered rings such as `ℚ` and `ℝ` -/

/-- **Strictly monotone polynomial interpretation over a partially ordered commutative ring.** Let
$D$ be a commutative ring equipped with a partial order (used for $D \in \{\mathbb{Q},
\mathbb{R}\}$), and write $D_{\ge 0} = \{x \in D \mid 0 \le x\}$. A strictly monotone polynomial
interpretation over $D$ for a signature $L$ consists of a positive step $\delta \in D$ ($0 <
\delta$) and, for each $k$-ary function symbol $f$, a polynomial $f_D \in D[x_1, \dots, x_k]$
mapping $D_{\ge 0}^k$ into $D_{\ge 0}$ that is strictly monotone in every argument with respect to
the relation $x >_\delta y \iff x - y \ge \delta$ on $D_{\ge 0}$, a strict order for the
usual rational and real instances. For a nullary symbol ($k = 0$),
strict monotonicity is vacuous and well-definedness requires a nonnegative constant. Weak
monotonicity with respect to $\ge$ is not required. Relation symbols of $L$ are unused.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definitions 2.7
and 2.8, p. 5)][neurauter2014polynomial]. -/
structure PolynomialInterpretationOver (D : Type*) [CommRing D] [PartialOrder D]
    (L : FirstOrder.Language.{u, v}) where
  /-- The positive threshold $\delta \in D$ defining $x >_\delta y \iff x - y \ge \delta$. -/
  delta : D
  /-- Positivity of $\delta$. -/
  delta_pos : 0 < delta
  /-- Polynomial $f_D \in D[x_1, \dots, x_k]$ for each $k$-ary symbol $f$. -/
  poly : ∀ {k : ℕ}, L.Functions k → MvPolynomial (Fin k) D
  /-- Well-definedness: $f_D$ maps $D_{\ge 0}^k$ into $D_{\ge 0}$. -/
  well_defined : ∀ {k : ℕ} (f : L.Functions k) (x : Fin k → D),
    (∀ i, 0 ≤ x i) → 0 ≤ MvPolynomial.eval x (poly f)
  /-- Strict monotonicity in every argument with respect to $>_\delta$ on $D_{\ge 0}$. -/
  strict_mono : ∀ {k : ℕ} (f : L.Functions k) (x : Fin k → D) (i : Fin k) (b : D),
    (∀ j, 0 ≤ x j) → 0 ≤ b → delta ≤ x i - b →
    delta ≤ MvPolynomial.eval x (poly f) - MvPolynomial.eval (Function.update x i b) (poly f)

/-- **Term evaluation under a polynomial interpretation over `D`.** Let $D$ be a commutative ring
equipped with a partial order. Evaluates a term $t$ over $L$ and variables $V$ at an assignment
$\alpha : V \to D$ by setting $[\alpha]_I(x) = \alpha(x)$ and $[\alpha]_I(f(t_1, \dots, t_k)) =
f_D([\alpha]_I(t_1), \dots, [\alpha]_I(t_k))$.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definitions 2.1
and 2.7, pp. 4–5)][neurauter2014polynomial]. -/
noncomputable def PolynomialInterpretationOver.evalTerm {D : Type*} [CommRing D] [PartialOrder D]
    {L : FirstOrder.Language.{u, v}} {V : Type w}
    (I : PolynomialInterpretationOver D L) (α : V → D) : L.Term V → D
  | .var x => α x
  | .func f ts => MvPolynomial.eval (fun i => I.evalTerm α (ts i)) (I.poly f)

/-- **Nonnegative assignments give nonnegative term evaluations.** Let $D$ be a commutative ring
equipped with a partial order. For every strictly monotone polynomial interpretation $I$ over $D$
of a signature $L$, every assignment $\alpha : V \to D$ satisfying $0 \le \alpha(x)$ for all
$x \in V$, and every term $t$ over $L$ and $V$, the evaluation $[\alpha]_I(t)$ satisfies
$0 \le [\alpha]_I(t)$.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definition 2.7,
p. 5)][neurauter2014polynomial]. -/
theorem PolynomialInterpretationOver.evalTerm_nonneg {D : Type*} [CommRing D] [PartialOrder D]
    {L : FirstOrder.Language.{u, v}} {V : Type w}
    (I : PolynomialInterpretationOver D L) (α : V → D) (hα : ∀ x, 0 ≤ α x) (t : L.Term V) :
    0 ≤ I.evalTerm α t := by
  induction t using FirstOrder.Language.Term.rec with
  | var x => exact hα x
  | func f ts ih => exact I.well_defined f (fun i => I.evalTerm α (ts i)) ih

/-- **Compatibility of a polynomial interpretation over `D` with a rule set.** Let $D$ be a
commutative ring equipped with a partial order. A strictly monotone polynomial interpretation $I$
over $D$ is compatible with a rule set $R$ when $[\alpha]_I(\ell) - [\alpha]_I(r) \ge \delta$ for
every rule $(\ell, r) \in R$ and every assignment $\alpha : V \to D$ with $0 \le \alpha(x)$ for
all $x \in V$. For $R = \emptyset$ this holds vacuously.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definitions 2.2,
2.7 and 2.8, pp. 4–5)][neurauter2014polynomial]. -/
def PolynomialInterpretationOver.Compatible {D : Type*} [CommRing D] [PartialOrder D]
    {L : FirstOrder.Language.{u, v}} {V : Type w}
    (I : PolynomialInterpretationOver D L) (R : Set (L.Term V × L.Term V)) : Prop :=
  ∀ l r, (l, r) ∈ R → ∀ α : V → D, (∀ x, 0 ≤ α x) → I.delta ≤ I.evalTerm α l - I.evalTerm α r

/-- **Polynomial termination over `D`.** Let $D$ be a commutative ring equipped with a partial
order (used for $D \in \{\mathbb{Q}, \mathbb{R}\}$). A rule set $R$ over $L$ and variables $V$ is
polynomially terminating over $D$ when there exists a strictly monotone polynomial interpretation
over $D$ compatible with $R$.

Source: [F. Neurauter and A. Middeldorp, *Polynomial Interpretations over the Natural, Rational and
Real Numbers Revisited*, *Logical Methods in Computer Science* 10(3:22), 2014 (§2, Definition 2.8,
p. 5)][neurauter2014polynomial]. -/
def PolyTerminatingOver (D : Type*) [CommRing D] [PartialOrder D]
    {L : FirstOrder.Language.{u, v}} {V : Type w}
    (R : Set (L.Term V × L.Term V)) : Prop :=
  ∃ I : PolynomialInterpretationOver D L, I.Compatible R

end MathlibExt.Logic.PolynomialTermination
