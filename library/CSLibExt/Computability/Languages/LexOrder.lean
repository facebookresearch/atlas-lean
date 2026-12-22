/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Computability.Language
public import Mathlib.Data.List.Lex
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Logic.Equiv.List
public import Mathlib.Order.CountableDenseLinearOrder
public import MathlibExt.SetTheory.Order.DenseLinearOrder

/-!
# Lexicographic orders of languages

Let $\Sigma$ be an alphabet with a strict linear order $<$. The lexicographic order $<_\ell$ on
the words over $\Sigma$ is given by $u <_\ell v$ if $u$ is a proper prefix of $v$, or $u = xay$
and $v = xbz$ for some letters $a < b$ and words $x, y, z$. Every language $L \subseteq \Sigma^*$
is then a linear order $(L, <_\ell)$. Here the alphabet is a type `α` with a linear order, the
words are `List α`, $<_\ell$ is the order `<` of `List α` (`Cslib.Language.lex_lt_iff`), and a
language `L` is ordered as the subtype `{w // w ∈ L}`.

## Main definitions

* `Cslib.Language.IsLexDense`: $(L, <_\ell)$ is dense.
* `Cslib.Language.HasLexOrderTypeEta`: $(L, <_\ell)$ has the order type $\eta$ of the rationals.
* `Cslib.Language.LexIsomorphic`: $(L, <_\ell)$ and $(L', <_\ell)$ are isomorphic.

## Main results

* `Cslib.Language.lex_lt_iff`: the order `<` of words is the lexicographic order above.
* `Cslib.Language.hasLexOrderTypeEta_iff`: over a countable alphabet, $(L, <_\ell)$ has order
  type $\eta$ exactly when $L$ is nonempty and $(L, <_\ell)$ is a dense linear order without
  endpoints.
* `Cslib.Language.lexIsomorphic_iff_exists_bijective_strictMono`: two lexicographic orders are
  isomorphic exactly when some bijection between the languages preserves $<_\ell$.

## References

* Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
  Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
  (*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
  the definitions of Section 2, in the numbering of that version.
-/

@[expose] public section

namespace Cslib.Language

/-- **The lexicographic order of words.** Let $\alpha$ be a type with a relation $<$. For words
$u, v$ over $\alpha$, the order $<$ on words over $\alpha$, which compares them letter by letter,
has $u < v$ exactly when $u$ is a proper prefix of $v$ (that is, $v = uz$ for a nonempty word $z$),
or $u = xay$ and $v = xbz$ for some letters $a < b$ and words $x, y, z$.

Source: derived here; the order on the right is the lexicographic order of Z. Ésik, *An undecidable
property of context-free linear orders*, *Information Processing Letters* 111(3), 2011, pp. 107–109,
doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1 (*An undecidable property of context-free
languages*), <https://arxiv.org/abs/1004.1736v1>: Section 1, p. 1. -/
theorem lex_lt_iff {α : Type*} [LT α] {u v : List α} :
    u < v ↔ (∃ z, z ≠ [] ∧ v = u ++ z) ∨
      ∃ (x y z : List α) (a b : α), a < b ∧ u = x ++ a :: y ∧ v = x ++ b :: z := by
  induction u generalizing v with
  | nil =>
    simp only [List.nil_lt_iff, List.nil_append, exists_eq_right', ne_eq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨x, y, z, a, b, -, h, -⟩)
      · exact h
      · simp at h
  | cons a u ih =>
    cases v with
    | nil =>
      simp only [List.not_lt_nil, false_iff, not_or, not_exists, not_and]
      exact ⟨fun z _ h ↦ by simp at h, fun x y z c d _ _ h ↦ by simp at h⟩
    | cons b v =>
      rw [List.cons_lt_cons_iff, ih]
      constructor
      · rintro (h | ⟨rfl, ⟨z, hz, rfl⟩ | ⟨x, y, z, c, d, hcd, rfl, rfl⟩⟩)
        · exact Or.inr ⟨[], u, v, a, b, h, rfl, rfl⟩
        · exact Or.inl ⟨z, hz, rfl⟩
        · exact Or.inr ⟨a :: x, y, z, c, d, hcd, rfl, rfl⟩
      · rintro (⟨z, hz, h⟩ | ⟨x, y, z, c, d, hcd, hu, hv⟩)
        · simp only [List.cons_append, List.cons.injEq] at h
          exact Or.inr ⟨h.1.symm, Or.inl ⟨z, hz, h.2⟩⟩
        · cases x with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hu hv
            obtain ⟨rfl, rfl⟩ := hu
            obtain ⟨rfl, rfl⟩ := hv
            exact Or.inl hcd
          | cons e x =>
            simp only [List.cons_append, List.cons.injEq] at hu hv
            obtain ⟨rfl, rfl⟩ := hu
            obtain ⟨rfl, rfl⟩ := hv
            exact Or.inr ⟨rfl, Or.inr ⟨x, y, z, c, d, hcd, rfl, rfl⟩⟩

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- **Dense lexicographic order.** Let $L$ be a language over an alphabet $\alpha$ with a linear
order, ordered by the lexicographic order $<_\ell$ of words: $u <_\ell v$ when $u$ is a proper
prefix of $v$, or $u = xay$ and $v = xbz$ for some letters $a < b$ and words $x, y, z$. The order
$(L, <_\ell)$ is *dense* if $L$ has at least two words and for all $u, v \in L$ with $u <_\ell v$
there is $w \in L$ with $u <_\ell w <_\ell v$.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
(*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
Section 1, p. 1 (the lexicographic order) and Section 2, p. 2 (dense linear orderings), in the
numbering of that version. -/
def IsLexDense (L : Language α) : Prop :=
  Nontrivial {w // w ∈ L} ∧ DenselyOrdered {w // w ∈ L}

/-- **Lexicographic order of type η.** Let $L$ be a language over an alphabet $\alpha$ with a linear
order, ordered by the lexicographic order $<_\ell$ of words: $u <_\ell v$ when $u$ is a proper
prefix of $v$, or $u = xay$ and $v = xbz$ for some letters $a < b$ and words $x, y, z$. The order
type of $(L, <_\ell)$ is $\eta$, the order type of the rationals, if $(L, <_\ell)$ is isomorphic to
$(\mathbb{Q}, <)$: there is a bijection $h : L \to \mathbb{Q}$ with
$u \le_\ell v \iff h(u) \le h(v)$ for all $u, v \in L$, where $u \le_\ell v$ means $u <_\ell v$ or
$u = v$.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
(*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
Section 1, p. 1 (the lexicographic order) and Section 2, p. 2 (isomorphism and the order type
$\eta$), in the numbering of that version. -/
def HasLexOrderTypeEta (L : Language α) : Prop :=
  Nonempty ({w // w ∈ L} ≃o ℚ)

/-- **Isomorphic lexicographic orders.** Let $L$ and $L'$ be languages over alphabets $\alpha$ and
$\beta$ with linear orders, each ordered by the lexicographic order $<_\ell$ of words ($u <_\ell v$
when $u$ is a proper prefix of $v$, or $u = xay$ and $v = xbz$ for some letters $a < b$ and words
$x, y, z$). The orders $(L, <_\ell)$ and $(L', <_\ell)$ are isomorphic, that is, have the same order
type, if there is a bijection $h : L \to L'$ with $u \le_\ell v \iff h(u) \le_\ell h(v)$ for all
$u, v \in L$, where $u \le_\ell v$ means $u <_\ell v$ or $u = v$.

Source: Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing
Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1
(*An undecidable property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>:
Section 1, p. 1 (the lexicographic order) and Section 2, p. 2 (isomorphic linear orderings), in the
numbering of that version. -/
def LexIsomorphic (L : Language α) (L' : Language β) : Prop :=
  Nonempty ({w // w ∈ L} ≃o {w // w ∈ L'})

/-- **Isomorphic lexicographic orders, by strictly monotone bijections.** Let $L$ and $L'$ be
languages over alphabets with linear orders, each ordered lexicographically ($<_\ell$). Then
$(L, <_\ell)$ and $(L', <_\ell)$ are isomorphic exactly when there is a bijection $h : L \to L'$
such that $u <_\ell v$ implies $h(u) <_\ell h(v)$ for all $u, v \in L$.

Source: derived here; the condition on the right is the definition of isomorphic linear orderings in
Z. Ésik, *An undecidable property of context-free linear orders*, *Information Processing Letters*
111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as arXiv:1004.1736v1 (*An undecidable
property of context-free languages*), <https://arxiv.org/abs/1004.1736v1>: Section 2, p. 2. -/
theorem lexIsomorphic_iff_exists_bijective_strictMono {L : Language α} {L' : Language β} :
    LexIsomorphic L L' ↔
      ∃ h : {w // w ∈ L} → {w // w ∈ L'}, Function.Bijective h ∧ StrictMono h :=
  ⟨fun ⟨e⟩ ↦ ⟨e, e.bijective, e.strictMono⟩,
    fun ⟨h, hbij, hmono⟩ ↦ ⟨hmono.orderIsoOfSurjective h hbij.2⟩⟩

/-- **Order type η, intrinsically.** Let $L$ be a language over a countable alphabet with a linear
order, ordered lexicographically ($<_\ell$). Then $(L, <_\ell)$ has order type $\eta$ exactly when
$L$ is nonempty and $(L, <_\ell)$ is a dense linear order without endpoints: $<_\ell$ is a strict
total order on $L$, between any two words $u <_\ell v$ of $L$ lies a third, and every word of $L$
has a smaller and a larger word in $L$.

Source: derived here; Z. Ésik, *An undecidable property of context-free linear orders*, *Information
Processing Letters* 111(3), 2011, pp. 107–109, doi:10.1016/j.ipl.2010.10.018; read as
arXiv:1004.1736v1 (*An undecidable property of context-free languages*),
<https://arxiv.org/abs/1004.1736v1>: Section 2, p. 2, recalls that, up to isomorphism, the countable
dense linear orderings are the rationals with or without a least or a greatest element. -/
theorem hasLexOrderTypeEta_iff [Countable α] {L : Language α} :
    HasLexOrderTypeEta L ↔ Nonempty {w // w ∈ L} ∧
      MetaMathlibExt.IsDenseLinearOrderWithoutEndpoints (α := {w // w ∈ L}) (· < ·) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨e.symm 0⟩, inferInstance, fun a b hab ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨q, h₁, h₂⟩ := exists_between (e.lt_iff_lt.2 hab)
      exact ⟨e.symm q, by simpa using e.lt_iff_lt.1 (h₁.trans_eq (e.apply_symm_apply q).symm),
        by simpa using e.lt_iff_lt.1 ((e.apply_symm_apply q).trans_lt h₂)⟩
    · obtain ⟨q, hq⟩ := exists_lt (e a)
      exact ⟨e.symm q, by simpa using e.symm.lt_iff_lt.2 hq⟩
    · obtain ⟨q, hq⟩ := exists_gt (e a)
      exact ⟨e.symm q, by simpa using e.symm.lt_iff_lt.2 hq⟩
  · rintro ⟨hne, -, hdense, hmin, hmax⟩
    have : DenselyOrdered {w // w ∈ L} := ⟨hdense⟩
    have : NoMinOrder {w // w ∈ L} := ⟨hmin⟩
    have : NoMaxOrder {w // w ∈ L} := ⟨hmax⟩
    exact Order.iso_of_countable_dense _ _

/-- **A lexicographic order of type η is dense.** Let $L$ be a language over an alphabet with a
linear order, ordered lexicographically ($<_\ell$). If $(L, <_\ell)$ has order type $\eta$, then
it is dense: $L$ has at least two words and between any two words $u <_\ell v$ of $L$ lies a
third.

Source: derived here. -/
theorem HasLexOrderTypeEta.isLexDense {L : Language α} (h : HasLexOrderTypeEta L) :
    IsLexDense L := by
  obtain ⟨e⟩ := h
  exact ⟨e.symm.injective.nontrivial, (denselyOrdered_iff_of_orderIsoClass e).2 inferInstance⟩

/-- **Isomorphism of lexicographic orders is reflexive.** Let $L$ be a language over an alphabet
with a linear order, ordered lexicographically ($<_\ell$). Then $(L, <_\ell)$ is isomorphic to
itself.

Source: derived here. -/
theorem LexIsomorphic.refl (L : Language α) : LexIsomorphic L L :=
  ⟨OrderIso.refl _⟩

/-- **Isomorphism of lexicographic orders is symmetric.** Let $L$ and $L'$ be languages over
alphabets with linear orders, each ordered lexicographically ($<_\ell$). If $(L, <_\ell)$ is
isomorphic to $(L', <_\ell)$, then $(L', <_\ell)$ is isomorphic to $(L, <_\ell)$.

Source: derived here. -/
theorem LexIsomorphic.symm {L : Language α} {L' : Language β} (h : LexIsomorphic L L') :
    LexIsomorphic L' L :=
  h.map OrderIso.symm

/-- **Isomorphism of lexicographic orders is transitive.** Let $L$, $L'$ and $L''$ be languages
over alphabets with linear orders, each ordered lexicographically ($<_\ell$). If $(L, <_\ell)$ is
isomorphic to $(L', <_\ell)$ and $(L', <_\ell)$ is isomorphic to $(L'', <_\ell)$, then
$(L, <_\ell)$ is isomorphic to $(L'', <_\ell)$.

Source: derived here. -/
theorem LexIsomorphic.trans {L : Language α} {L' : Language β} {L'' : Language γ}
    (h : LexIsomorphic L L') (h' : LexIsomorphic L' L'') : LexIsomorphic L L'' :=
  h.elim fun e ↦ h'.elim fun e' ↦ ⟨e.trans e'⟩

/-- **Lexicographic orders of type η are isomorphic.** Let $L$ and $L'$ be languages over
alphabets with linear orders, each ordered lexicographically ($<_\ell$). If $(L, <_\ell)$ and
$(L', <_\ell)$ both have order type $\eta$, then they are isomorphic.

Source: derived here. -/
theorem HasLexOrderTypeEta.lexIsomorphic {L : Language α} {L' : Language β}
    (h : HasLexOrderTypeEta L) (h' : HasLexOrderTypeEta L') : LexIsomorphic L L' :=
  h.elim fun e ↦ h'.elim fun e' ↦ ⟨e.trans e'.symm⟩

/-- **Isomorphic lexicographic orders are dense together.** Let $L$ and $L'$ be languages over
alphabets with linear orders, each ordered lexicographically ($<_\ell$). If $(L, <_\ell)$ and
$(L', <_\ell)$ are isomorphic, then one is dense exactly when the other is.

Source: derived here. -/
theorem LexIsomorphic.isLexDense_iff {L : Language α} {L' : Language β}
    (h : LexIsomorphic L L') : IsLexDense L ↔ IsLexDense L' := by
  obtain ⟨e⟩ := h
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨e.injective.nontrivial, (denselyOrdered_iff_of_orderIsoClass e).1 h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨e.symm.injective.nontrivial, (denselyOrdered_iff_of_orderIsoClass e).2 h₂⟩

/-- **Isomorphic lexicographic orders have order type η together.** Let $L$ and $L'$ be languages
over alphabets with linear orders, each ordered lexicographically ($<_\ell$). If $(L, <_\ell)$ and
$(L', <_\ell)$ are isomorphic, then one has order type $\eta$ exactly when the other has.

Source: derived here. -/
theorem LexIsomorphic.hasLexOrderTypeEta_iff {L : Language α} {L' : Language β}
    (h : LexIsomorphic L L') : HasLexOrderTypeEta L ↔ HasLexOrderTypeEta L' := by
  obtain ⟨e⟩ := h
  exact ⟨fun ⟨f⟩ ↦ ⟨e.symm.trans f⟩, fun ⟨f⟩ ↦ ⟨e.trans f⟩⟩

end Cslib.Language
