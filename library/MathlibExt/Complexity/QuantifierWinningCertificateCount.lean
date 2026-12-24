/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Reduced choice certificates for finite binary quantifier trees -/

@[expose] public section
namespace QuantifiedCert

/-- **A finite binary evaluation tree with independent truth labels at its leaves.**
A false node flag means universal branching, and a true flag means existential branching.
The subtrees may differ: fixing the next bit need not give identical residual instances.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.5.3, p. 160, equation (11), <https://theory.cs.princeton.edu/complexity/book.pdf>.
This represents the evaluations after successive Boolean variable restrictions. -/
inductive Tree where | leaf (v : Bool) | node (existential : Bool) (l r : Tree)

/-- **Certificates store choices only in subtrees required for the claimed verdict.**
To justify true at an existential node, select one successful child. To justify false,
certify both children. The universal node exchanges the two rules; a matching leaf has
one trivial certificate and a mismatching leaf has none.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.5.3, p. 160, equation (11), <https://theory.cs.princeton.edu/complexity/book.pdf>.
The certificate type interprets addition as choice and multiplication as pairing. -/
def Cert (b : Bool) : Tree → Type
  | .leaf v => if v=b then Unit else Empty
  | .node e l r => if e=b then Cert b l ⊕ Cert b r else Cert b l × Cert b r

private instance finiteCert (b : Bool) (t : Tree) : Finite (Cert b t) := by
  induction t with
  | leaf v => by_cases h : v=b <;> simp only [Cert,h,↓reduceIte] <;> infer_instance
  | node e l r il ir => by_cases h : e=b <;> simp only [Cert,h,↓reduceIte] <;> infer_instance

/-- **The numerical evaluator adds the counts for choices and multiplies for obligations.**
Counts are ordinary natural numbers, not arithmetic modulo a field. In particular a
positive sum of several alternatives cannot vanish through cancellation.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.5.3, p. 160, equation (11), <https://theory.cs.princeton.edu/complexity/book.pdf>.
This uses the sum-product operation from the arithmetization in an exact count. -/
def tally (b : Bool) : Tree → Nat
  | .leaf v => if v=b then 1 else 0
  | .node e l r => if e=b then tally b l+tally b r else tally b l*tally b r

/-- **Compute ordinary quantified truth by disjunction or conjunction.**
For each internal flag, existential means that one true child suffices while universal
means both children must be true. No assignments to unreachable choices are stored.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.5.3, p. 160, equation (11), <https://theory.cs.princeton.edu/complexity/book.pdf>.
This is the Boolean evaluation against which the arithmetic counts are checked. -/
def truth : Tree → Bool
  | .leaf v => v | .node e l r => if e then truth l || truth r else truth l && truth r

/-- **Dualize the tree by switching quantifiers and complementing leaf verdicts.**
The same branch structure is retained; a winning certificate now witnesses false instead.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.5.3, p. 160, equation (11), <https://theory.cs.princeton.edu/complexity/book.pdf>.
This makes the dual evaluation explicit for the finite certificate count. -/
def dual : Tree → Tree
  | .leaf v => .leaf (!v) | .node e l r => .node (!e) (dual l) (dual r)

/-- **Certificate cardinality gives both the numerical count and the Boolean verdict.**
For a finite binary evaluation tree and either claimed bit, the number of reduced
certificates equals the sum-product tally and is positive exactly for the correct bit.
Complementing every leaf and interchanging every quantifier preserves the count after
negating the claimed bit. This counts certificates on the tree, not off-path strategies.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §8.5.3, p. 160, equation (11), <https://theory.cs.princeton.edu/complexity/book.pdf>.
The text uses a sum/product expression to test a quantified predicate. The cardinal
interpretation and dual count are proved here over the naturals. -/
theorem counts (t : Tree) (b : Bool) : Nat.card (Cert b t)=tally b t ∧
    (0<tally b t ↔ truth t=b) ∧
    tally (!b) (dual t)=tally b t := by
  induction t with
  | leaf v => cases v <;> cases b <;> simp [Cert,tally,truth,dual,Nat.card_eq_fintype_card]
  | node e l r il ir =>
    cases e <;> cases b <;> simp_all [Cert,tally,truth,dual,Nat.card_sum,Nat.card_prod]; grind

end QuantifiedCert
