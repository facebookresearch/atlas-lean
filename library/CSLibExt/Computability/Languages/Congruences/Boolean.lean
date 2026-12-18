/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Ported from fairinternal/formal-math at `7f0f951227ee766bba21a6d5a5e56d9065fe85aa`.
Original formalization by Zeina Migeed (@migeed-z); ported with permission.
-/

module

public import CSLibExt.Computability.Languages.Congruences.Recognition
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Prod

/-!
# Syntactic monoids and Boolean operations

Complement does not change syntactic indistinguishability.  Intersections and unions are
recognized by the product of recognizers, so their syntactic monoids are quotients of a submonoid
of the product.  These facts give the algebraic closure of finite syntactic monoids under the
Boolean language operations.
-/

@[expose] public section

open scoped Computability

namespace Cslib.Language

universe u v w

variable {Symbol : Type u}

/-- **Complement preserves syntactic equivalence.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. For every language $L$ and all words $u, v$, $u$ and $v$ are
syntactically equivalent for the complement of $L$ if and only if they are syntactically equivalent
for $L$.

Read as a statement about the congruences themselves: the syntactic congruence of the complement of
$L$ equals the syntactic congruence of $L$. -/
theorem syntacticRel_compl_iff (L : Language Symbol) (x y : FreeMonoid Symbol) :
    syntacticRel Lᶜ x y ↔ syntacticRel L x y := by
  classical
  constructor <;> intro h u v
  · constructor
    · intro hx
      by_contra hy
      exact (h u v).mpr hy hx
    · intro hy
      by_contra hx
      exact (h u v).mp hx hy
  · exact not_congr (h u v)

theorem syntacticRel_compl (L : Language Symbol) (x y : FreeMonoid Symbol) :
    syntacticRel Lᶜ x y = syntacticRel L x y :=
  propext (syntacticRel_compl_iff L x y)

/-- Complementing a language leaves its syntactic congruence unchanged. -/
theorem syntacticCon_compl (L : Language Symbol) : syntacticCon Lᶜ = syntacticCon L := by
  apply Con.ext
  exact syntacticRel_compl_iff L

/-- **The syntactic monoids of a language and its complement are isomorphic.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. For every language $L$, the syntactic monoids of $L$ and of its
complement are isomorphic, by the map sending the class of a word to the class of the same word; the
two congruences coincide. -/
def syntacticMonoidComplEquiv (L : Language Symbol) : SyntacticMonoid Lᶜ ≃* SyntacticMonoid L :=
  Con.congr (MulEquiv.refl _) <| by
    simpa using syntacticCon_compl L

@[simp]
theorem syntacticMonoidComplEquiv_morphism (L : Language Symbol) (x : FreeMonoid Symbol) :
    syntacticMonoidComplEquiv L (syntacticMorphism Lᶜ x) = syntacticMorphism L x :=
  rfl

/-- **Complement preserves finiteness of the syntactic monoid.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. For every language $L$, the syntactic monoid of the complement of $L$
is finite if and only if the syntactic monoid of $L$ is finite. -/
theorem finite_syntacticMonoid_compl_iff (L : Language Symbol) :
    Finite (SyntacticMonoid Lᶜ) ↔ Finite (SyntacticMonoid L) := by
  constructor
  · intro _
    exact Finite.of_injective (syntacticMonoidComplEquiv L).symm
      (syntacticMonoidComplEquiv L).symm.injective
  · intro _
    exact Finite.of_injective (syntacticMonoidComplEquiv L)
      (syntacticMonoidComplEquiv L).injective

/-- **Syntactic equivalence passes to the intersection.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. If words $u, v$ are syntactically equivalent for $L$ and for $K$, then
they are syntactically equivalent for $L \cap K$.

Read as a statement about the congruences themselves: the intersection of the syntactic congruences
of $L$ and $K$ is contained in the syntactic congruence of $L \cap K$. -/
theorem syntacticRel_inter {L K : Language Symbol} {x y : FreeMonoid Symbol}
    (hL : syntacticRel L x y) (hK : syntacticRel K x y) : syntacticRel (L ⊓ K) x y := by
  intro u v
  rw [Language.mem_inf, Language.mem_inf]
  exact and_congr (hL u v) (hK u v)

/-- **Syntactic equivalence passes to the union.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. If words $u, v$ are syntactically equivalent for $L$ and for $K$, then
they are syntactically equivalent for $L \cup K$.

Read as a statement about the congruences themselves: the intersection of the syntactic congruences
of $L$ and $K$ is contained in the syntactic congruence of $L \cup K$. -/
theorem syntacticRel_union {L K : Language Symbol} {x y : FreeMonoid Symbol}
    (hL : syntacticRel L x y) (hK : syntacticRel K x y) : syntacticRel (L ⊔ K) x y := by
  intro u v
  change (_ ∈ L ∨ _ ∈ K) ↔ (_ ∈ L ∨ _ ∈ K)
  exact or_congr (hL u v) (hK u v)

/-- **Syntactic equivalence passes to the difference.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. If words $u, v$ are syntactically equivalent for $L$ and for $K$, then
they are syntactically equivalent for $L \setminus K$.

Read as a statement about the congruences themselves: the intersection of the syntactic congruences
of $L$ and $K$ is contained in the syntactic congruence of $L \setminus K$. -/
theorem syntacticRel_diff {L K : Language Symbol} {x y : FreeMonoid Symbol}
    (hL : syntacticRel L x y) (hK : syntacticRel K x y) : syntacticRel (L - K) x y := by
  intro u v
  rw [Language.mem_sub, Language.mem_sub]
  exact and_congr (hL u v) (not_congr (hK u v))

/-- The common refinement of two syntactic congruences refines the congruence of the
intersection. -/
theorem syntacticCon_inf_le_inter (L K : Language Symbol) :
    syntacticCon L ⊓ syntacticCon K ≤ syntacticCon (L ⊓ K) := by
  intro x y h
  exact syntacticRel_inter h.1 h.2

/-- The common refinement of two syntactic congruences refines the congruence of the union. -/
theorem syntacticCon_inf_le_union (L K : Language Symbol) :
    syntacticCon L ⊓ syntacticCon K ≤ syntacticCon (L ⊔ K) := by
  intro x y h
  exact syntacticRel_union h.1 h.2

/-- The common refinement of two syntactic congruences refines the congruence of the
difference. -/
theorem syntacticCon_inf_le_diff (L K : Language Symbol) :
    syntacticCon L ⊓ syntacticCon K ≤ syntacticCon (L - K) := by
  intro x y h
  exact syntacticRel_diff h.1 h.2

/-- **The product of recognizers recognizes the intersection.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. A monoid homomorphism $\varphi$ from the free monoid to a monoid $N$,
together with a subset $A \subseteq N$, recognizes a language $L$ when $L = \{w : \varphi(w) \in
A\}$. The product of two homomorphisms $\varphi_1, \varphi_2$ is the homomorphism $w \mapsto
(\varphi_1(w), \varphi_2(w))$ into the product monoid. If $\varphi_1$ with $A_1$ recognizes $L$ and
$\varphi_2$ with $A_2$ recognizes $K$, then the product $\varphi_1 \times \varphi_2$ with the set
$A_1 \times A_2$ of pairs $(p_1, p_2)$ with $p_1 \in A_1$ and $p_2 \in A_2$ recognizes $L \cap K$.
-/
theorem Recognizes.inter {Carrier₁ : Type v} {Carrier₂ : Type w}
    [Monoid Carrier₁] [Monoid Carrier₂]
    {L K : Language Symbol} {left : FreeMonoid Symbol →* Carrier₁}
    {right : FreeMonoid Symbol →* Carrier₂} {acceptL : Set Carrier₁}
    {acceptK : Set Carrier₂} (hL : Recognizes L left acceptL)
    (hK : Recognizes K right acceptK) :
    Recognizes (L ⊓ K) (left.prod right)
      {p | p.1 ∈ acceptL ∧ p.2 ∈ acceptK} := by
  intro x
  rw [Language.mem_inf]
  change (_ ∈ L ∧ _ ∈ K) ↔ left x ∈ acceptL ∧ right x ∈ acceptK
  exact and_congr (hL x) (hK x)

/-- **The product of recognizers recognizes the union.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. A monoid homomorphism $\varphi$ from the free monoid to a monoid $N$,
together with a subset $A \subseteq N$, recognizes a language $L$ when $L = \{w : \varphi(w) \in
A\}$. The product of two homomorphisms $\varphi_1, \varphi_2$ is the homomorphism $w \mapsto
(\varphi_1(w), \varphi_2(w))$ into the product monoid. If $\varphi_1$ with $A_1$ recognizes $L$ and
$\varphi_2$ with $A_2$ recognizes $K$, then the product $\varphi_1 \times \varphi_2$ with the set of
pairs $(p_1, p_2)$ such that $p_1 \in A_1$ or $p_2 \in A_2$ recognizes $L \cup K$. -/
theorem Recognizes.union {Carrier₁ : Type v} {Carrier₂ : Type w}
    [Monoid Carrier₁] [Monoid Carrier₂]
    {L K : Language Symbol} {left : FreeMonoid Symbol →* Carrier₁}
    {right : FreeMonoid Symbol →* Carrier₂} {acceptL : Set Carrier₁}
    {acceptK : Set Carrier₂} (hL : Recognizes L left acceptL)
    (hK : Recognizes K right acceptK) :
    Recognizes (L ⊔ K) (left.prod right)
      {p | p.1 ∈ acceptL ∨ p.2 ∈ acceptK} := by
  intro x
  change (_ ∈ L ∨ _ ∈ K) ↔ left x ∈ acceptL ∨ right x ∈ acceptK
  exact or_congr (hL x) (hK x)

/-- **The product of recognizers recognizes the difference.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. A monoid homomorphism $\varphi$ from the free monoid to a monoid $N$,
together with a subset $A \subseteq N$, recognizes a language $L$ when $L = \{w : \varphi(w) \in
A\}$. The product of two homomorphisms $\varphi_1, \varphi_2$ is the homomorphism $w \mapsto
(\varphi_1(w), \varphi_2(w))$ into the product monoid. If $\varphi_1$ with $A_1$ recognizes $L$ and
$\varphi_2$ with $A_2$ recognizes $K$, then the product $\varphi_1 \times \varphi_2$ with the set of
pairs $(p_1, p_2)$ such that $p_1 \in A_1$ and $p_2 \notin A_2$ recognizes the difference $L
\setminus K$. -/
theorem Recognizes.diff {Carrier₁ : Type v} {Carrier₂ : Type w}
    [Monoid Carrier₁] [Monoid Carrier₂]
    {L K : Language Symbol} {left : FreeMonoid Symbol →* Carrier₁}
    {right : FreeMonoid Symbol →* Carrier₂} {acceptL : Set Carrier₁}
    {acceptK : Set Carrier₂} (hL : Recognizes L left acceptL)
    (hK : Recognizes K right acceptK) :
    Recognizes (L - K) (left.prod right)
      {p | p.1 ∈ acceptL ∧ p.2 ∉ acceptK} := by
  intro x
  rw [Language.mem_sub]
  change (_ ∈ L ∧ _ ∉ K) ↔ left x ∈ acceptL ∧ right x ∉ acceptK
  exact and_congr (hL x) (not_congr (hK x))

/-- **Intersection preserves finiteness of the syntactic monoid.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. If the syntactic monoids of languages $L$ and $K$ are finite, then the
syntactic monoid of $L \cap K$ is finite. -/
theorem finite_syntacticMonoid_inter (L K : Language Symbol)
    [Finite (SyntacticMonoid L)] [Finite (SyntacticMonoid K)] :
    Finite (SyntacticMonoid (L ⊓ K)) :=
  finite_syntacticMonoid_of_recognizer
    ((syntacticMorphism L).prod (syntacticMorphism K))
    {p | p.1 ∈ syntacticAccept L ∧ p.2 ∈ syntacticAccept K}
    ((recognizes_syntacticMorphism L).inter (recognizes_syntacticMorphism K))

/-- **Union preserves finiteness of the syntactic monoid.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. If the syntactic monoids of languages $L$ and $K$ are finite, then the
syntactic monoid of $L \cup K$ is finite. -/
theorem finite_syntacticMonoid_union (L K : Language Symbol)
    [Finite (SyntacticMonoid L)] [Finite (SyntacticMonoid K)] :
    Finite (SyntacticMonoid (L ⊔ K)) :=
  finite_syntacticMonoid_of_recognizer
    ((syntacticMorphism L).prod (syntacticMorphism K))
    {p | p.1 ∈ syntacticAccept L ∨ p.2 ∈ syntacticAccept K}
    ((recognizes_syntacticMorphism L).union (recognizes_syntacticMorphism K))

/-- **Difference preserves finiteness of the syntactic monoid.**
Words over an alphabet $\Sigma$ form the free monoid under concatenation, and a language is a set of
words. Two words $u, v$ are syntactically equivalent for a language $L$ when $xuy \in L \iff xvy \in
L$ for all words $x, y$; this is a congruence, the syntactic congruence of $L$, and the quotient is
the syntactic monoid of $L$. If the syntactic monoids of languages $L$ and $K$ are finite, then the
syntactic monoid of $L \setminus K$ is finite. -/
theorem finite_syntacticMonoid_diff (L K : Language Symbol)
    [Finite (SyntacticMonoid L)] [Finite (SyntacticMonoid K)] :
    Finite (SyntacticMonoid (L - K)) :=
  finite_syntacticMonoid_of_recognizer
    ((syntacticMorphism L).prod (syntacticMorphism K))
    {p | p.1 ∈ syntacticAccept L ∧ p.2 ∉ syntacticAccept K}
    ((recognizes_syntacticMorphism L).diff (recognizes_syntacticMorphism K))

end Cslib.Language
