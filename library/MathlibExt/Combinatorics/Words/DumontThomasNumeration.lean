/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.Combinatorics.InfiniteWord.PureMorphicWord
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Dumont–Thomas numeration

For an admissible sequence, `morphIterate_getElem_eq_substitutionAutomaton_tail` identifies
the letter at its weighted position with the final state of the substitution automaton.
The theorem `substitutionAutomaton_admissibleSequence` identifies the state after each digit
with the corresponding letter of the sequence.

For a substitution with a two-sided periodic point of least period $p$ and growing seed,
`dumontThomasRep_quotient_remainder_pos` splits a positive position's complement representation
into a quotient representation and a chain of $p$ admissible pairs. The chain starts at the
letter at the quotient position and selects the letter at the original position. If the original
chain has just $p$ pairs, the quotient is zero.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*,
  INTEGERS 24 (2024), Article A112, pp. 1–27. Neutral padding follows Lemma 7.1 (p. 19),
  using the automaton identities (7) and (8) of Section 6. Tail injectivity and order follow
  Lemma 3.12 (pp. 10–11), using the weighted-length bound and uniqueness in Lemmas 3.3 and 3.4.
  The positive quotient–remainder result follows Definition 4.7, Remark 4.8, and the positive
  case of Lemma 4.9 (pp. 14–16), using the right-hand expansion of Theorem 4.1 (p. 11).
  The binary image and value formulas specialize Definition 4.3 and Lemma 8.3 to the
  length-two setting of Proposition 9.1 (pp. 24–25).
  <https://math.colgate.edu/~integers/y112/y112.pdf>
* Jean-Marie Dumont and Alain Thomas, *Systèmes de numération et fonctions fractales relatifs aux
  substitutions*, Theoretical Computer Science 65 (2) (1989), pp. 153–169, Lemmas 1.1 and 1.3
  (the originals of Lemmas 3.3 and 3.4, respectively).
* The positive quotient–remainder proof adapts the weighted-length argument from
  `MetaMathlibExt.dumontThomas_numeration` in
  `MathlibExt/Combinatorics/Words/DumontThomasRightNumeration.lean`.
* `iterate_left_seed` and `left_prefix` come from `DumontThomasRepresentationRange.lean`.
  The left seed proof mirrors `IsTwoSidedPeriodicPoint.iterate_right_seed`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Substitutions in the sense of Labbé and Lepšová.** A substitution is a map $\eta$ sending
each letter of an alphabet $A$ to a finite word over $A$, extended to finite words by
concatenation, such that $\eta$ is non-erasing (the word $\eta(a)$ is nonempty for every letter
$a \in A$) and some letter $a \in A$ is growing, that is, $|\eta^k(a)| \to \infty$ as
$k \to \infty$, where $\eta^k$ is the $k$-th iterate of $\eta$. The alphabet $A$ need not be
finite.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Section 2 (Preliminaries). -/
public def IsSubstitution {A : Type*} (η : A → List A) : Prop :=
  IsNonErasing η ∧
    ∃ a, Filter.Tendsto (fun k => (morphIterate η k [a]).length) Filter.atTop Filter.atTop

/-- **A non-erasing letter map with a growing letter is a substitution.** Suppose each letter
has a nonempty image under $\eta$, and one letter $a$ has iterated images whose lengths tend to
infinity. Then $\eta$ is a substitution. -/
public theorem IsSubstitution.of_nonempty_images {A : Type*} {η : A → List A} {a : A}
    (hne : ∀ b, η b ≠ [])
    (ha : Filter.Tendsto (fun k => (morphIterate η k [a]).length) Filter.atTop Filter.atTop) :
    IsSubstitution η := ⟨isNonErasing_iff.mpr hne, a, ha⟩

/-- **Substitutions are non-erasing.** Every substitution $\eta$ in the sense of Labbé and
Lepšová is non-erasing: $\eta(a)$ is a nonempty word for every letter $a$.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 2. -/
public theorem IsSubstitution.isNonErasing {A : Type*} {η : A → List A}
    (h : IsSubstitution η) : IsNonErasing η := h.1

/-- **Admissible sequence.** Let $\eta$ send each letter of an alphabet $A$ to a finite word
over $A$, and let $k \ge 0$. A finite sequence $(m_i, a_i)_{0 \le i \le k}$ of pairs, each made
of a finite word $m_i$ over $A$ and a letter $a_i \in A$, is admissible with respect to $\eta$
when the word $m_i a_i$ is a prefix of $\eta(a_{i+1})$ for every $i < k$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Definition 3.1 (after Dumont and Thomas). -/
public def IsAdmissibleSequence {A : Type*} (η : A → List A) (s : ℕ → List A × A) (k : ℕ) :
    Prop :=
  ∀ i < k, (s i).1 ++ [(s i).2] <+: η (s (i + 1)).2

/-- **Adjacent prefixes give an admissible sequence.** For each $i < k$, suppose the word
$m_i a_i$ is a prefix of $\eta(a_{i+1})$. Then the pairs $(m_i,a_i)$ for $0 \le i \le k$ are
admissible for $\eta$. -/
public theorem IsAdmissibleSequence.of_prefixes {A : Type*} {η : A → List A}
    {s : ℕ → List A × A} {k : ℕ} (h : ∀ i < k, (s i).1 ++ [(s i).2] <+: η (s (i + 1)).2) :
    IsAdmissibleSequence η s k := h

/-- **Admissible sequences starting from a letter.** Let $\eta$ map each letter of an alphabet
$A$ to a finite word over $A$, and let $a \in A$. A finite sequence $(m_i, a_i)_{0 \le i \le k}$
of pairs, each made of a finite word $m_i$ over $A$ and a letter $a_i \in A$, is
$a$-admissible when it is admissible with respect to $\eta$ and moreover the word $m_k a_k$ is a
prefix of $\eta(a)$.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Definition 3.1. -/
public def IsLetterAdmissibleSequence {A : Type*} (η : A → List A) (a : A)
    (s : ℕ → List A × A) (k : ℕ) : Prop :=
  IsAdmissibleSequence η s k ∧ (s k).1 ++ [(s k).2] <+: η a

/-- **The top prefix of a letter-admissible sequence.** An admissible sequence of pairs
$(m_i,a_i)$ for $0 \le i \le k$ is $a$-admissible if its last pair gives a prefix
$m_k a_k$ of $\eta(a)$. -/
public theorem IsLetterAdmissibleSequence.of_top_prefix {A : Type*} {η : A → List A} {a : A}
    {s : ℕ → List A × A} {k : ℕ} (hs : IsAdmissibleSequence η s k)
    (h : (s k).1 ++ [(s k).2] <+: η a) : IsLetterAdmissibleSequence η a s k := ⟨hs, h⟩

/-- **One-term sequences are admissible.** Let $\eta$ send each letter of an alphabet $A$ to a
finite word over $A$. Every one-term sequence $(m_0, a_0)$, with $m_0$ a finite word over $A$
and $a_0 \in A$, is admissible with respect to $\eta$: the admissibility condition is vacuous
for a sequence with the single index $0$.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Definition 3.1. -/
public theorem isAdmissibleSequence_zero {A : Type*} (η : A → List A) (s : ℕ → List A × A) :
    IsAdmissibleSequence η s 0 := fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- **Substitution automaton.** Let $\eta$ map each letter of an alphabet $A$ to a finite word
over $A$. The substitution automaton $\mathcal{A}_{\eta,\cdot}$ of $\eta$ is the deterministic
automaton with output whose states are the letters of $A$ (the alphabet need not be finite):
reading a digit $i \in \mathbb{N}$ in the state $b$ moves to the letter $\eta(b)_i$ of $\eta(b)$
at position $i$, counting from $0$, and is undefined when $i \ge |\eta(b)|$. For a letter $b$
and a finite word $w$ of digits, the automaton started at $b$ returns the state reached after
reading $w$ from left to right (on the empty word this is $b$ itself), or no state when some step
of the run is undefined.

Every state is final, so a digit word is accepted from a letter $b$ exactly when the run from $b$
is defined. When $A$ is finite, digits outside the paper's alphabet
$\{0, \dots, \max_c |\eta(c)| - 1\}$ are never readable, so the accepted language is unchanged.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Section 2 (the DFAO `𝒜_{η,a}`). -/
public def substitutionAutomaton {A : Type*} (η : A → List A) : A → List ℕ → Option A
  | b, [] => some b
  | b, i :: w => (η b)[i]?.bind fun c => substitutionAutomaton η c w

/-- **The substitution automaton on the empty word.** For every letter map $\eta$ and every
letter $b$, the substitution automaton $\mathcal{A}_{\eta,\cdot}$ started at $b$ ends in the
state $b$ after reading the empty digit word.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 2. -/
public theorem substitutionAutomaton_nil {A : Type*} (η : A → List A) (b : A) :
    substitutionAutomaton η b [] = some b := rfl

/-- **Reading a nonempty digit word.** Let $\eta$ be a letter map, $b$ a letter, $i$ a digit and
$w$ a digit word. If $i < |\eta(b)|$, then the value of the substitution automaton started at $b$
on the word $iw$ (the digit $i$ followed by $w$) equals its value started at $\eta(b)_i$ on $w$,
where $\eta(b)_i$ is the letter of $\eta(b)$ at position $i$, counting from $0$. If
$i \ge |\eta(b)|$, the run on $iw$ is undefined.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 2. -/
public theorem substitutionAutomaton_cons {A : Type*} (η : A → List A) (b : A) (i : ℕ)
    (w : List ℕ) :
    substitutionAutomaton η b (i :: w) =
      (η b)[i]?.bind fun c => substitutionAutomaton η c w := rfl

namespace substitutionAutomaton_admissibleSequence

private theorem run_append {A : Type*} (η : A → List A) (x : A) (u v : List ℕ) :
    substitutionAutomaton η x (u ++ v) =
      (substitutionAutomaton η x u).bind (fun a => substitutionAutomaton η a v) := by
  induction u generalizing x with
  | nil => rfl
  | cons d u ih =>
    simp only [List.cons_append, substitutionAutomaton_cons, ih, Option.bind_assoc]

end substitutionAutomaton_admissibleSequence

/-- **The automaton reads off the letters of an admissible sequence.** Let $\eta : A \to A^*$ be a
morphism (no non-erasing substitution assumption is needed), let $x$ be a letter, let $k \ge 1$,
and let $(m_i, a_i)_{i = 0, \dots, k-1}$ be an $x$-admissible sequence. Then for every $i < k$, the
substitution automaton started at $x$ ends in the state $a_i$ after reading the digit word
$|m_{k-1}|\,|m_{k-2}| \cdots |m_i|$, whose digits are the lengths of $m_{k-1}, \dots, m_i$ in this
order.

Labbé and Lepšová (Lemma 3.6) assume $\eta$ is a substitution; the statement for an arbitrary
letter-to-word map $\eta$ is derived here.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 3.6. -/
public theorem substitutionAutomaton_admissibleSequence {A : Type*} (η : A → List A)
    (k : ℕ) (hk : 1 ≤ k) (x : A) (s : ℕ → List A × A)
    (hs : IsLetterAdmissibleSequence η x s (k - 1)) :
    ∀ i < k,
      substitutionAutomaton η x ((List.range (k - i)).map fun t => (s (k - 1 - t)).1.length) =
        some (s i).2 := by
  have step {m : List A} {a b : A} (h : m ++ [a] <+: η b) :
      (η b)[m.length]? = some a := by
    obtain ⟨rest, hrest⟩ := h
    rw [← hrest, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have run (n : ℕ) (hn : n < k) :
      substitutionAutomaton η x ((List.range (n + 1)).map fun t => (s (k - 1 - t)).1.length) =
        some (s (k - 1 - n)).2 := by
    induction n with
    | zero =>
      change substitutionAutomaton η x [(s (k - 1)).1.length] = some (s (k - 1)).2
      simp only [substitutionAutomaton_cons, step hs.2, Option.bind_some,
        substitutionAutomaton_nil]
    | succ n ih =>
      have hp : (s (k - 1 - (n + 1))).1 ++ [(s (k - 1 - (n + 1))).2] <+:
          η (s (k - 1 - n)).2 := by
        simpa only [show k - 1 - (n + 1) + 1 = k - 1 - n by omega] using
          hs.1 (k - 1 - (n + 1)) (by omega)
      rw [@List.range_succ (n + 1), List.map_append,
        substitutionAutomaton_admissibleSequence.run_append, ih (by omega)]
      simp only [List.map_singleton, Option.bind_some, substitutionAutomaton_cons, step hp,
        substitutionAutomaton_nil]
  intro i hi
  simpa only [show k - 1 - i + 1 = k - i by omega, show k - 1 - (k - 1 - i) = i by omega]
    using run (k - 1 - i) (by omega)

/-- **Two runs of the Fibonacci automaton.** For the Fibonacci substitution $0 \mapsto 01$,
$1 \mapsto 0$ on the alphabet $\{0, 1\}$, the substitution automaton started at the letter $0$
ends in the state $0$ after reading the digit word $10$, and its run on the digit word $11$ is
undefined, so $11$ is rejected.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 2 and Proposition 9.2 (Fibonacci substitution). -/
public theorem substitutionAutomaton_fibonacci_small :
    substitutionAutomaton (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) 0 [1, 0] = some 0 ∧
      substitutionAutomaton (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) 0 [1, 1] =
        none := by
  decide

/-- **Letter-map iterates preserve concatenation.** For a letter map $\eta$ with its
extension by concatenation, every iterate of the extension sends the concatenation of two
finite words to the concatenation of their images. -/
public theorem morphIterate_append {A : Type*} (η : A → List A) (k : ℕ) (u v : List A) :
    morphIterate η k (u ++ v) = morphIterate η k u ++ morphIterate η k v := by
  induction k with
  | zero => simp only [morphIterate_zero]
  | succ k ih => simp only [morphIterate_succ, ih, morphExtend_append]

namespace morphIterate_getElem_eq_substitutionAutomaton_tail

private theorem iterate_split {A : Type*} (η : A → List A) {w u v : List A}
    (h : morphExtend η w = u ++ v) (n : ℕ) :
    morphIterate η (n + 1) w = morphIterate η n u ++ morphIterate η n v := by
  induction n with
  | zero => simpa only [morphIterate_succ_right, morphIterate_zero] using h
  | succ n ih =>
    rw [morphIterate_succ η (n + 1), ih, morphExtend_append, ← morphIterate_succ,
      ← morphIterate_succ]

-- The suffix after the selected letter absorbs the unvisited part of each image.
private theorem read_with_suffix {A : Type*} (η : A → List A) (s : ℕ → List A × A)
    (p : ℕ) (x : A) (suffix : List A)
    (hs : 0 < p → IsLetterAdmissibleSequence η x s (p - 1)) :
    ∃ a, (morphIterate η p (x :: suffix))[
        ∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length]? = some a ∧
      substitutionAutomaton η x ((List.range p).reverse.map fun j => (s j).1.length) = some a := by
  induction p generalizing x suffix with
  | zero => exact ⟨x, by simp [morphIterate_zero, substitutionAutomaton]⟩
  | succ p ih =>
    obtain ⟨hadm, rest, hrest⟩ := hs (Nat.zero_lt_succ p)
    simp only [Nat.add_one_sub_one] at hadm hrest
    have himage : η x = (s p).1 ++ (s p).2 :: rest := by
      simpa using hrest.symm
    have hstep : (η x)[(s p).1.length]? = some (s p).2 := by
      rw [himage, List.getElem?_append_right (Nat.le_refl _)]
      simp
    have hsplit : morphExtend η (x :: suffix) =
        (s p).1 ++ (s p).2 :: (rest ++ morphExtend η suffix) := by
      change morphExtend η ([x] ++ suffix) = _
      rw [morphExtend_append, morphExtend_singleton, himage, List.append_assoc]
      rfl
    rw [iterate_split η hsplit p, Finset.sum_range_succ,
      List.getElem?_append_right (by omega), Nat.add_sub_cancel,
      List.range_succ, List.reverse_append]
    simp only [List.reverse_singleton, List.singleton_append, List.map_cons,
      substitutionAutomaton_cons, hstep, Option.bind_some]
    apply ih
    intro hp
    refine ⟨fun i hi => hadm i (by omega), ?_⟩
    simpa [Nat.sub_add_cancel hp] using hadm (p - 1) (by omega)

end morphIterate_getElem_eq_substitutionAutomaton_tail

set_option linter.unusedVariables false in
/-- **Letters of an iterated image are read by the automaton.** Let $\eta$ be a substitution
on an alphabet $A$, let $p \ge 1$ and $x \in A$, let $(m_i, a_i)_{i = 0, \dots, p-1}$ be an
$x$-admissible sequence, and put $\ell = \sum_{j=0}^{p-1} |\eta^j(m_j)|$. Let
$\mathcal{A}_{\eta,x}$ be the automaton of $\eta$ started at $x$. Then $\eta^p(x)$ has a letter
at position $\ell$ (counting from $0$) exactly when the run of $\mathcal{A}_{\eta,x}$ on the
digit word $|m_{p-1}|\,|m_{p-2}| \cdots |m_0|$ is defined, and in that case this letter is the
state in which the run ends.

In the source the digit word is $\mathrm{tail}_{\eta,p,x}(\ell)$; by Lemmas 3.3 and 3.9 the
$x$-admissible sequences correspond bijectively to the positions $\ell < |\eta^p(x)|$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 3.11. -/
public theorem morphIterate_getElem_eq_substitutionAutomaton_tail {A : Type*}
    (η : A → List A) (hη : IsSubstitution η) (p : ℕ) (hp : 1 ≤ p) (x : A)
    (s : ℕ → List A × A) (hs : IsLetterAdmissibleSequence η x s (p - 1)) :
    (morphIterate η p [x])[∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length]? =
      substitutionAutomaton η x ((List.range p).reverse.map fun j => (s j).1.length) := by
  obtain ⟨a, hread, hrun⟩ :=
    morphIterate_getElem_eq_substitutionAutomaton_tail.read_with_suffix η s p x [] (fun _ => hs)
  exact hread.trans hrun.symm

-- Keep the source's named hypothesis even though the admissible chain alone gives the bound.
set_option linter.unusedVariables false in
/-- **Weighted length of an admissible sequence.** Let $\eta$ be a substitution on an alphabet
$A$, extended to finite words by concatenation, and let $(m_i, a_i)_{0 \le i \le k}$ be a
sequence of pairs of a finite word $m_i$ over $A$ and a letter $a_i \in A$ that is admissible
with respect to $\eta$. Then $\sum_{j=0}^{k} |\eta^j(m_j)| < |\eta^k(m_k a_k)|$, where
$\eta^j$ is the $j$-th iterate of $\eta$ and $|w|$ is the length of a word $w$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 3.3 (Dumont and Thomas, Lemma 1.1). -/
public theorem admissibleSequence_weightedLength_lt {A : Type*} (η : A → List A)
    (hη : IsSubstitution η) (s : ℕ → List A × A) (k : ℕ) (hs : IsAdmissibleSequence η s k) :
    ∑ j ∈ Finset.range (k + 1), (morphIterate η j (s j).1).length <
      (morphIterate η k ((s k).1 ++ [(s k).2])).length := by
  -- Read the shorter chain from the terminal letter `aₖ`.
  have hadm (hk : 0 < k) : IsLetterAdmissibleSequence η (s k).2 s (k - 1) := by
    refine ⟨fun i hi => hs i (by omega), ?_⟩
    simpa only [Nat.sub_add_cancel hk] using hs (k - 1) (by omega)
  obtain ⟨a, hread, _⟩ :=
    morphIterate_getElem_eq_substitutionAutomaton_tail.read_with_suffix η s k (s k).2 [] hadm
  obtain ⟨hlen, _⟩ := List.getElem?_eq_some_iff.mp hread
  rw [Finset.sum_range_succ, morphIterate_append,
    List.length_append]
  omega

/-- **A shorter top word gives a smaller weighted length.** Let $\eta$ be a substitution, let
$x$ be a letter, and let $(m_i, a_i)_{0 \le i \le n}$ and $(m'_i, a'_i)_{0 \le i \le n}$ be
$x$-admissible sequences with respect to $\eta$ with $|m_n| < |m'_n|$. Then
$\sum_{j=0}^{n} |\eta^j(m_j)| < \sum_{j=0}^{n} |\eta^j(m'_j)|$. -/
private theorem weightedLength_lt_of_top_length_lt {A : Type*} {η : A → List A}
    (hη : IsSubstitution η) {x : A} {u v : ℕ → List A × A} {n : ℕ}
    (hu : IsLetterAdmissibleSequence η x u n) (hv : IsLetterAdmissibleSequence η x v n)
    (hlt : (u n).1.length < (v n).1.length) :
    ∑ j ∈ Finset.range (n + 1), (morphIterate η j (u j).1).length <
      ∑ j ∈ Finset.range (n + 1), (morphIterate η j (v j).1).length := by
  -- The upper endpoint of the smaller digit's block is at most the larger digit's weight.
  have hpre : (u n).1 ++ [(u n).2] <+: (v n).1 :=
    List.prefix_of_prefix_length_le hu.2 (List.IsPrefix.trans ⟨[(v n).2], rfl⟩ hv.2) (by
      simpa only [List.length_append, List.length_singleton] using Nat.succ_le_of_lt hlt)
  have himage := morphIterate_prefix hpre η n
  refine (admissibleSequence_weightedLength_lt η hη u n hu.1).trans_le
    (himage.length_le.trans ?_)
  rw [Finset.sum_range_succ (n := n)]
  exact Nat.le_add_left _ _

/-- **Equal top lengths give equal top pairs.** Let $\eta$ map each letter to a finite word,
let $x$ be a letter, and let $(m_i, a_i)_{0 \le i \le n}$ and $(m'_i, a'_i)_{0 \le i \le n}$ be
$x$-admissible sequences with respect to $\eta$ with $|m_n| = |m'_n|$. Then
$(m_n, a_n) = (m'_n, a'_n)$. -/
private theorem top_eq_of_top_length_eq {A : Type*} {η : A → List A} {x : A}
    {u v : ℕ → List A × A} {n : ℕ}
    (hu : IsLetterAdmissibleSequence η x u n) (hv : IsLetterAdmissibleSequence η x v n)
    (heq : (u n).1.length = (v n).1.length) : u n = v n := by
  have hlen : ((u n).1 ++ [(u n).2]).length = ((v n).1 ++ [(v n).2]).length := by
    simp [heq]
  have hwords := (List.prefix_of_prefix_length_le hu.2 hv.2 hlen.le).eq_of_length hlen
  obtain ⟨hm, ha⟩ := List.append_inj hwords heq
  exact Prod.ext hm (by simpa using ha)

/-- **Admissible sequences are determined by their weighted length.** Let $\eta$ be a
substitution on an alphabet $A$, let $b \in A$ and $k \in \mathbb{N}$, and let
$(m_i, a_i)_{i = 0, \dots, k}$ and $(m'_i, a'_i)_{i = 0, \dots, k}$ be two $b$-admissible
sequences with $\sum_{j=0}^{k} |\eta^j(m_j)| = \sum_{j=0}^{k} |\eta^j(m'_j)|$. Then
$(m_i, a_i) = (m'_i, a'_i)$ for every $i \le k$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 3.4 (Dumont and Thomas, Lemma 1.3). -/
public theorem letterAdmissibleSequence_eq_of_weightedLength_eq {A : Type*}
    (η : A → List A) (hη : IsSubstitution η) (k : ℕ) (b : A) (s s' : ℕ → List A × A)
    (hs : IsLetterAdmissibleSequence η b s k) (hs' : IsLetterAdmissibleSequence η b s' k)
    (hsum : ∑ j ∈ Finset.range (k + 1), (morphIterate η j (s j).1).length =
      ∑ j ∈ Finset.range (k + 1), (morphIterate η j (s' j).1).length) :
    ∀ i ≤ k, s i = s' i := by
  have top (n : ℕ) (x : A) (hu : IsLetterAdmissibleSequence η x s n)
      (hv : IsLetterAdmissibleSequence η x s' n)
      (hw : ∑ j ∈ Finset.range (n + 1), (morphIterate η j (s j).1).length =
        ∑ j ∈ Finset.range (n + 1), (morphIterate η j (s' j).1).length) : s n = s' n := by
    -- The common weight rules out a shorter top word on either side.
    refine top_eq_of_top_length_eq hu hv
      (le_antisymm (Nat.le_of_not_gt fun hlt => ?_) (Nat.le_of_not_gt fun hlt => ?_))
    · exact (weightedLength_lt_of_top_length_lt hη hv hu hlt).ne' hw
    · exact (weightedLength_lt_of_top_length_lt hη hu hv hlt).ne hw
  induction k generalizing b with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    exact top 0 b hs hs' hsum
  | succ k ih =>
    have htop := top (k + 1) b hs hs' hsum
    have hshort : IsLetterAdmissibleSequence η (s (k + 1)).2 s k :=
      ⟨fun i hi => hs.1 i (Nat.lt_succ_of_lt hi), hs.1 k k.lt_succ_self⟩
    have hshort' : IsLetterAdmissibleSequence η (s (k + 1)).2 s' k := by
      rw [htop]
      exact ⟨fun i hi => hs'.1 i (Nat.lt_succ_of_lt hi), hs'.1 k k.lt_succ_self⟩
    simp only [Finset.sum_range_succ (n := k + 1), htop] at hsum
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact htop
    · exact ih (s (k + 1)).2 hshort hshort' (Nat.add_right_cancel hsum) i
        (Nat.le_of_lt_succ hi)

/-- **Tails are injective and order-preserving.** Let $\eta$ be a substitution, let $x$ be a
letter, let $p \ge 1$, and let $(m_j, a_j)_{j = 0, \dots, p-1}$ and
$(m'_j, a'_j)_{j = 0, \dots, p-1}$ be $x$-admissible sequences. Put
$n = \sum_{j<p} |\eta^j(m_j)|$ and $n' = \sum_{j<p} |\eta^j(m'_j)|$, and let $t$ and $t'$ be the
digit words $|m_{p-1}| \cdots |m_0|$ and $|m'_{p-1}| \cdots |m'_0|$. Then $n = n'$ if and only if
$t = t'$, and $n < n'$ if and only if $t$ is lexicographically smaller than $t'$, with digits
compared as natural numbers.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 3.12. -/
public theorem tail_injective_and_strictMono {A : Type*} (η : A → List A)
    (hη : IsSubstitution η) (p : ℕ) (hp : 1 ≤ p) (x : A) (s s' : ℕ → List A × A)
    (hs : IsLetterAdmissibleSequence η x s (p - 1))
    (hs' : IsLetterAdmissibleSequence η x s' (p - 1)) :
    ((∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length =
        ∑ j ∈ Finset.range p, (morphIterate η j (s' j).1).length) ↔
      (List.range p).reverse.map (fun j => (s j).1.length) =
        (List.range p).reverse.map (fun j => (s' j).1.length)) ∧
    ((∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length <
        ∑ j ∈ Finset.range p, (morphIterate η j (s' j).1).length) ↔
      (List.range p).reverse.map (fun j => (s j).1.length) <
        (List.range p).reverse.map (fun j => (s' j).1.length)) := by
  let weight (q : ℕ) (u : ℕ → List A × A) :=
    ∑ j ∈ Finset.range q, (morphIterate η j (u j).1).length
  let digits (q : ℕ) (u : ℕ → List A × A) := (List.range q).reverse.map fun j => (u j).1.length
  have weight_lt_of_top_lt {u v : ℕ → List A × A} {q : ℕ} {b : A}
      (hu : IsLetterAdmissibleSequence η b u q) (hv : IsLetterAdmissibleSequence η b v q)
      (hlt : (u q).1.length < (v q).1.length) : weight (q + 1) u < weight (q + 1) v :=
    weightedLength_lt_of_top_length_lt hη hu hv hlt
  have weight_lt_iff (u v : ℕ → List A × A) (q : ℕ) (b : A)
      (hu : 0 < q → IsLetterAdmissibleSequence η b u (q - 1))
      (hv : 0 < q → IsLetterAdmissibleSequence η b v (q - 1)) :
      weight q u < weight q v ↔ digits q u < digits q v := by
    induction q generalizing b with
    | zero => simp [weight, digits]
    | succ q ih =>
      have hu := hu q.succ_pos
      have hv := hv q.succ_pos
      simp only [Nat.add_one_sub_one] at hu hv
      -- Reversing the range brings the most significant digit to the head.
      simp only [digits, List.range_succ (n := q), List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons, List.cons_lt_cons_iff]
      rcases lt_trichotomy (u q).1.length (v q).1.length with hlt | heq | hgt
      · simp [hlt, weight_lt_of_top_lt hu hv hlt]
      · -- Equal digits pick the same prefix and next letter in the common image.
        have htop : u q = v q := top_eq_of_top_length_eq hu hv heq
        have shorten {t : ℕ → List A × A} (ht : IsAdmissibleSequence η t q) (hq : 0 < q) :
            IsLetterAdmissibleSequence η (t q).2 t (q - 1) := by
          refine ⟨fun i hi => ht i (by omega), ?_⟩
          simpa only [Nat.sub_add_cancel hq] using ht (q - 1) (by omega)
        have hshort' (hq : 0 < q) : IsLetterAdmissibleSequence η (u q).2 v (q - 1) := by
          rw [htop]
          exact shorten hv.1 hq
        simpa only [weight, Finset.sum_range_succ (n := q), htop, Nat.add_lt_add_iff_right,
          heq, lt_self_iff_false, false_or, true_and] using ih (u q).2 (shorten hu.1) hshort'
      · simp [Nat.lt_asymm hgt, hgt.ne.symm, Nat.lt_asymm (weight_lt_of_top_lt hv hu hgt)]
  change (weight p s = weight p s' ↔ digits p s = digits p s') ∧
    (weight p s < weight p s' ↔ digits p s < digits p s')
  have hlt := weight_lt_iff s s' p x (fun _ => hs) (fun _ => hs')
  refine ⟨⟨?_, ?_⟩, hlt⟩
  · intro h
    have hpair := letterAdmissibleSequence_eq_of_weightedLength_eq η hη (p - 1) x s s' hs hs'
      (by simpa only [Nat.sub_add_cancel hp] using h)
    apply List.map_congr_left
    intro j hj
    have hjlt := List.mem_range.mp (List.mem_reverse.mp hj)
    rw [hpair j (by omega)]
  · intro h
    rcases lt_trichotomy (weight p s) (weight p s') with hab | he | hba
    · have hd := hlt.mp hab
      rw [h] at hd
      exact (List.lt_irrefl _ hd).elim
    · exact he
    · have hd := (weight_lt_iff s' s p x (fun _ => hs') (fun _ => hs)).mp hba
      rw [h] at hd
      exact (List.lt_irrefl _ hd).elim

/-- **Two-sided periodic points.** Let $\eta$ map each letter of an alphabet $A$ to a finite
word over $A$, extended to finite words by concatenation, with iterates $\eta^j$; let
$u = (u_i)_{i \in \mathbb{Z}}$ be a two-sided word over $A$ and let $p$ be a natural number.
Then $u$ is a two-sided periodic point of $\eta$ with period $p$ when $p \ge 1$, for every
natural number $n$ the word $\eta^p(u_0 u_1 \cdots u_{n-1})$ is a prefix of the right-infinite
word $u_0 u_1 u_2 \cdots$, and for every natural number $m$ the word
$\eta^p(u_{-m} \cdots u_{-2} u_{-1})$ is a suffix of the left-infinite word
$\cdots u_{-3} u_{-2} u_{-1}$.

When $\eta$ is non-erasing this says that $\eta^p(u) = u$, where $\eta$ acts on the two-sided
word $\cdots u_{-2} u_{-1} \mid u_0 u_1 \cdots$ letterwise and keeps the origin between
$\eta(u_{-1})$ and $\eta(u_0)$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Section 2 (periodic points `Per(η)`). -/
public def IsTwoSidedPeriodicPoint {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ) : Prop :=
  1 ≤ p ∧
    (∀ n i (hi : i < (morphIterate η p ((List.range n).map fun j : ℕ => u j)).length),
      (morphIterate η p ((List.range n).map fun j : ℕ => u j))[i] = u i) ∧
    ∀ m i (hi : i < (morphIterate η p
        ((List.range m).reverse.map fun j : ℕ => u (-1 - (j : ℤ)))).length),
      (morphIterate η p ((List.range m).reverse.map fun j : ℕ => u (-1 - (j : ℤ))))[
        (morphIterate η p ((List.range m).reverse.map fun j : ℕ => u (-1 - (j : ℤ)))).length -
          1 - i]'(by omega) = u (-1 - (i : ℤ))

/-- **Two-sided periodicity from finite prefixes and suffixes.** Let $p \ge 1$. If the $p$-fold
image of each finite prefix on the right of the origin agrees with the corresponding prefix of
$u$, and the $p$-fold image of each finite suffix on the left agrees with the corresponding
suffix of $u$, then $u$ is a two-sided periodic point with period $p$. -/
public theorem IsTwoSidedPeriodicPoint.of_prefix_suffix {A : Type*} {η : A → List A}
    {u : ℤ → A} {p : ℕ} (hp : 1 ≤ p)
    (hprefix : ∀ n i (hi : i < (morphIterate η p ((List.range n).map fun j : ℕ => u j)).length),
      (morphIterate η p ((List.range n).map fun j : ℕ => u j))[i] = u i)
    (hsuffix : ∀ m i (hi : i < (morphIterate η p
        ((List.range m).reverse.map fun j : ℕ => u (-1 - (j : ℤ)))).length),
      (morphIterate η p ((List.range m).reverse.map fun j : ℕ => u (-1 - (j : ℤ))))[
        (morphIterate η p ((List.range m).reverse.map fun j : ℕ => u (-1 - (j : ℤ)))).length -
          1 - i]'(by omega) = u (-1 - (i : ℤ))) :
    IsTwoSidedPeriodicPoint η u p := ⟨hp, hprefix, hsuffix⟩

/-- **Periods of two-sided periodic points are positive.** Let $\eta$ send each letter of an
alphabet $A$ to a finite word over $A$. If a two-sided word $u : \mathbb{Z} \to A$ is a
periodic point of $\eta$ with period $p$, then $p \ge 1$.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 2. -/
public theorem IsTwoSidedPeriodicPoint.one_le {A : Type*} {η : A → List A} {u : ℤ → A} {p : ℕ}
    (h : IsTwoSidedPeriodicPoint η u p) : 1 ≤ p := h.1

/-- **Two-sided periodic points with growing seed.** Let $\eta$ map each letter of an alphabet
$A$ to a finite word over $A$, extended to finite words by concatenation, with iterates
$\eta^k$; let $u = (u_i)_{i \in \mathbb{Z}}$ be a two-sided word over $A$ and let $p$ be a
natural number. Then $u$ is a periodic point of $\eta$ with growing seed and least period $p$
when $\eta$ is a substitution, $p$ is the least natural number $q$ such that $u$ is a two-sided
periodic point of $\eta$ with period $q$, and both seed letters $u_{-1}$ and $u_0$ are growing,
that is, $|\eta^k(u_{-1})| \to \infty$ and $|\eta^k(u_0)| \to \infty$ as $k \to \infty$.

This is the standing hypothesis of Sections 4 to 9 of the source.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Sections 2 and 4 (two-sided periodic point with growing
seed `s = u₋₁|u₀`, and its period). -/
public def IsPeriodicPointWithGrowingSeed {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ) :
    Prop :=
  IsSubstitution η ∧ IsLeast {q | IsTwoSidedPeriodicPoint η u q} p ∧
    Filter.Tendsto (fun k => (morphIterate η k [u 0]).length) Filter.atTop Filter.atTop ∧
    Filter.Tendsto (fun k => (morphIterate η k [u (-1)]).length) Filter.atTop Filter.atTop

/-- **A least period and two growing seed letters.** If $\eta$ is a substitution, $p$ is a
period of the two-sided word $u$ no larger than any other period, and the iterated image lengths
of $u_0$ and $u_{-1}$ both tend to infinity, then $u$ is a periodic point with growing seed and
least period $p$. -/
public theorem IsPeriodicPointWithGrowingSeed.of_least_period {A : Type*} {η : A → List A}
    {u : ℤ → A} {p : ℕ} (hη : IsSubstitution η) (hp : IsTwoSidedPeriodicPoint η u p)
    (hle : ∀ q, IsTwoSidedPeriodicPoint η u q → p ≤ q)
    (h₀ : Filter.Tendsto (fun k => (morphIterate η k [u 0]).length) Filter.atTop Filter.atTop)
    (hneg : Filter.Tendsto (fun k => (morphIterate η k [u (-1)]).length)
      Filter.atTop Filter.atTop) :
    IsPeriodicPointWithGrowingSeed η u p := ⟨hη, ⟨hp, fun q hq => hle q hq⟩, h₀, hneg⟩

/-- **Periodic points with growing seed are two-sided periodic points.** Let $\eta$ map each
letter of an alphabet $A$ to a finite word over $A$, let $u = (u_i)_{i \in \mathbb{Z}}$ be a
two-sided word over $A$ and let $p$ be a natural number. If $u$ is a two-sided periodic point
of $\eta$ with growing seed and least period $p$, then $u$ is a two-sided periodic point of
$\eta$ with period $p$.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 4. -/
public theorem IsPeriodicPointWithGrowingSeed.isTwoSidedPeriodicPoint {A : Type*}
    {η : A → List A} {u : ℤ → A} {p : ℕ} (h : IsPeriodicPointWithGrowingSeed η u p) :
    IsTwoSidedPeriodicPoint η u p := h.2.1.1

/-- **Dumont–Thomas complement representations.** Let $\eta$ map each letter of an alphabet $A$
to a finite word over $A$, extended to finite words by concatenation, with iterates $\eta^j$;
let $u = (u_i)_{i \in \mathbb{Z}}$ be a two-sided word over $A$ and let $p$ be a natural
number. A finite word $w$ of natural-number digits is a Dumont–Thomas complement
representation of an integer $n$ with respect to $\eta$, $u$ and $p$ when one of the following
four conditions holds. Either $n = 0$ and $w$ is the one-digit word $0$; or $n = -1$ and $w$ is
the one-digit word $1$; or $n = N$ for a natural number $N \ge 1$ and there are a natural
number $k$ divisible by $p$ and a $u_0$-admissible sequence $(m_i, a_i)_{0 \le i \le k-1}$
such that the word $m_{k-1} m_{k-2} \cdots m_{k-p}$ is nonempty,
$u_0 u_1 \cdots u_{N-1} = \eta^{k-1}(m_{k-1}) \cdots \eta^0(m_0)$ and $w$ is the digit word
$0, |m_{k-1}|, \ldots, |m_0|$; or $n = -N$ for a natural number $N \ge 2$ and, writing
$L_k = |\eta^k(u_{-1})|$, there are a natural number $k$ divisible by $p$ with $N \le L_k$
and a $u_{-1}$-admissible sequence $(m_i, a_i)_{0 \le i \le k-1}$ such that
$\eta^{p-1}(m_{k-1}) \cdots \eta^0(m_{k-p}) \, a_{k-p} \ne \eta^p(u_{-1})$,
$u_{-L_k} u_{-L_k+1} \cdots u_{-N-1} = \eta^{k-1}(m_{k-1}) \cdots \eta^0(m_0)$ (the empty word
when $N = L_k$) and $w$ is the digit word $1, |m_{k-1}|, \ldots, |m_0|$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Section 4 (definition of Dumont–Thomas complement
numeration systems for `ℤ`). -/
public def IsDumontThomasRep {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ) (n : ℤ)
    (w : List ℕ) : Prop :=
  (n = 0 ∧ w = [0]) ∨ (n = -1 ∧ w = [1]) ∨
    (∃ (N k : ℕ) (s : ℕ → List A × A), 1 ≤ N ∧ n = N ∧ p ∣ k ∧
      IsLetterAdmissibleSequence η (u 0) s (k - 1) ∧
      ((List.range p).map fun t => (s (k - 1 - t)).1).flatten ≠ [] ∧
      (List.range N).map (fun j : ℕ => u j) =
        ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten ∧
      w = 0 :: (List.range k).reverse.map fun j => (s j).1.length) ∨
    (∃ (N k : ℕ) (s : ℕ → List A × A), 2 ≤ N ∧ n = -N ∧ p ∣ k ∧
      N ≤ (morphIterate η k [u (-1)]).length ∧
      IsLetterAdmissibleSequence η (u (-1)) s (k - 1) ∧
      ((List.range p).map fun t => morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++
          [(s (k - p)).2] ≠ morphIterate η p [u (-1)] ∧
      (List.range ((morphIterate η k [u (-1)]).length - N)).map
          (fun t : ℕ => u ((t : ℤ) - (morphIterate η k [u (-1)]).length)) =
        ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten ∧
      w = 1 :: (List.range k).reverse.map fun j => (s j).1.length)

/-- **A Dumont–Thomas representation of a positive position.** Suppose $N \ge 1$, $p$ divides
$k$, and $(m_i,a_i)_{0 \le i < k}$ is a $u_0$-admissible sequence whose leading $p$ words do not
all vanish. If the iterated images of the words in descending order of depth concatenate to the
length-$N$ right prefix of $u$, then prefixing the lengths $|m_{k-1}|,\ldots,|m_0|$ by $0$
gives a representation of $N$. -/
public theorem IsDumontThomasRep.of_pos {A : Type*} {η : A → List A} {u : ℤ → A} {p N k : ℕ}
    {s : ℕ → List A × A} (hN : 1 ≤ N) (hk : p ∣ k)
    (hs : IsLetterAdmissibleSequence η (u 0) s (k - 1))
    (htop : ((List.range p).map fun t => (s (k - 1 - t)).1).flatten ≠ [])
    (hpre : (List.range N).map (fun j : ℕ => u j) =
      ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten) :
    IsDumontThomasRep η u p N (0 :: (List.range k).reverse.map fun j => (s j).1.length) :=
  Or.inr (Or.inr (Or.inl ⟨N, k, s, hN, rfl, hk, hs, htop, hpre, rfl⟩))

/-- **A Dumont–Thomas representation of zero.** For every map $\eta$ sending each letter of an
alphabet $A$ to a finite word over $A$, every two-sided word $u = (u_i)_{i \in \mathbb{Z}}$ over
$A$ and every natural number $p$, the one-digit word $0$ is a Dumont–Thomas complement
representation of the integer $0$ with respect to $\eta$, $u$ and $p$.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 4 (definition of `rep_u`). -/
public theorem isDumontThomasRep_zero {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ) :
    IsDumontThomasRep η u p 0 [0] := Or.inl ⟨rfl, rfl⟩

/-- **Dumont–Thomas representation of minus one.** Let $\eta$ send each letter of an alphabet
$A$ to a finite word over $A$, let $u$ be a two-sided infinite word over $A$, and let $p$ be a
natural number. Then the one-digit word $1$ is the Dumont–Thomas complement representation of
$-1$ for $\eta$, $u$ and $p$, that is, $\operatorname{rep}_u(-1) = 1$; no hypothesis on $\eta$,
$u$ or $p$ is needed.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 4 (definition of `rep_u`). -/
public theorem isDumontThomasRep_neg_one {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ) :
    IsDumontThomasRep η u p (-1) [1] := Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- **Seed automaton.** Let $\eta$ be a letter map and let $s = b|a$ be the seed formed by the
letters $b$ and $a$. The automaton $\mathcal{A}_{\eta,s}$ has a new initial state, which is not
final, with a transition labelled $0$ to $a$ and a transition labelled $1$ to $b$; from a letter
it runs like the substitution automaton $\mathcal{A}_{\eta,\cdot}$. So its value on a digit word
is: undefined on the empty word; $\mathcal{A}_{\eta,a}(w)$ on $0w$, the state reached from $a$ by
reading $w$ (undefined when that run is undefined); $\mathcal{A}_{\eta,b}(w)$ on $1w$, likewise;
and undefined on every word whose first digit is at least $2$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Section 6 (the automaton `𝒜_{η,s}`). -/
public def seedAutomaton {A : Type*} (η : A → List A) (b a : A) : List ℕ → Option A
  | [] => none
  | 0 :: w => substitutionAutomaton η a w
  | 1 :: w => substitutionAutomaton η b w
  | (_ + 2) :: _ => none

/-- **Seed automaton after reading the digit 0.** Let $\eta$ be a letter map, let $a$ and $b$ be
letters, and let $\mathcal{A}_{\eta,s}$ be the seed automaton for the seed $s = b|a$. For every
digit word $w$, the value of $\mathcal{A}_{\eta,s}$ on the word $0w$ (the digit $0$ followed by
$w$) equals the value $\mathcal{A}_{\eta,a}(w)$ of the substitution automaton started at $a$ on
$w$: either both are undefined, or both are the same state.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 6, Equation (automata relations). -/
public theorem seedAutomaton_zero_cons {A : Type*} (η : A → List A) (b a : A) (w : List ℕ) :
    seedAutomaton η b a (0 :: w) = substitutionAutomaton η a w := rfl

/-- **Seed automaton after reading the digit 1.** Let $\eta$ be a letter map, let $a$ and $b$ be
letters, and let $\mathcal{A}_{\eta,s}$ be the seed automaton for the seed $s = b|a$. For every
digit word $w$, the value of $\mathcal{A}_{\eta,s}$ on the word $1w$ (the digit $1$ followed by
$w$) equals the value $\mathcal{A}_{\eta,b}(w)$ of the substitution automaton started at $b$ on
$w$: either both are undefined, or both are the same state.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 6, Equation (automata relations). -/
public theorem seedAutomaton_one_cons {A : Type*} (η : A → List A) (b a : A) (w : List ℕ) :
    seedAutomaton η b a (1 :: w) = substitutionAutomaton η b w := rfl

/-- **The seed automaton rejects the empty word.** Let $\eta$ send each letter of an alphabet
$A$ to a finite word over $A$, and let $a, b \in A$. The automaton $\mathcal{A}_{\eta,s}$ of
the seed $s = b|a$ does not accept the empty word.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 6. -/
public theorem seedAutomaton_nil {A : Type*} (η : A → List A) (b a : A) :
    seedAutomaton η b a [] = none := rfl

/-- **Digit word along last letters.** Let $\eta$ send each letter of an alphabet $A$ to a
finite word over $A$. For $k \in \mathbb{N}$ and a letter $c \in A$, the word
$\mathrm{last}_{\eta,k}(c)$ of natural numbers is defined by recursion on $k$:
$\mathrm{last}_{\eta,0}(c)$ is the empty word; if $\eta(c)$ is nonempty with last letter $d$,
then $\mathrm{last}_{\eta,k+1}(c)$ is the digit $|\eta(c)| - 1$ followed by
$\mathrm{last}_{\eta,k}(d)$; and if $\eta(c)$ is empty, then $\mathrm{last}_{\eta,k+1}(c)$ is
the empty word.

For a substitution $\eta$, a number $p \ge 1$ and a letter $c \in A$, the word
$\mathrm{last}_{\eta,p}(c)$ is the digit word of the last position of $\eta^p(c)$, written
$\mathrm{tail}_{\eta,p,c}(|\eta^p(c)| - 1)$ in the source. In Section 7 of the source, where
$u : \mathbb{Z} \to A$ is a two-sided periodic point of $\eta$ with least period $p$ and seed
letters $u_{-1}$ and $u_0$, the words $W_{\max} = \mathrm{last}_{\eta,p}(u_{-1})$ and
$W_{\min} = 0^p$ are used.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Section 7 (the words `W_min` and `W_max`). -/
public def lastLetterDigits {A : Type*} (η : A → List A) : ℕ → A → List ℕ
  | 0, _ => []
  | k + 1, c =>
    match (η c).getLast? with
    | some d => ((η c).length - 1) :: lastLetterDigits η k d
    | none => []

/-- **Recurrence for the last-letter digit word.** Let $\eta$ map each letter of an alphabet $A$
to a finite word over $A$. For a natural number $j$ and a letter $e \in A$, the last-letter
digit word of $j$ steps from $e$ is obtained by repeating the following step $j$ times, starting
at $e$ and stopping early if the image of the current letter is empty: from the current letter
$x$, record the digit $|\eta(x)| - 1$ and move to the last letter of $\eta(x)$. Let $c, d \in A$
and let $k$ be a natural number. If $\eta(c)$ is nonempty and its last letter is $d$, then the
last-letter digit word of $k + 1$ steps from $c$ is the digit $|\eta(c)| - 1$ followed by the
last-letter digit word of $k$ steps from $d$.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 7. -/
public theorem lastLetterDigits_succ_of_getLast? {A : Type*} (η : A → List A) (k : ℕ) (c d : A)
    (h : (η c).getLast? = some d) :
    lastLetterDigits η (k + 1) c = ((η c).length - 1) :: lastLetterDigits η k d := by
  simp [lastLetterDigits, h]

/- At depth zero there is no last-letter digit. -/
public theorem lastLetterDigits_zero {A : Type*} (η : A → List A) (a : A) :
    lastLetterDigits η 0 a = [] := rfl

/-- **Last-letter digit word for the Fibonacci substitution.** Let $\varphi$ be the Fibonacci
substitution on the alphabet $\{0, 1\}$, given by $\varphi(0) = 01$ and $\varphi(1) = 0$.
Following the last letter twice from the letter $1$, where each step from a letter $c$ records
the digit $|\varphi(c)| - 1$ and moves to the last letter of $\varphi(c)$, gives the digit word
$01$: the word $\varphi(1) = 0$ gives the digit $|\varphi(1)| - 1 = 0$ and ends with $0$, and
then the word $\varphi(0) = 01$ gives the digit $|\varphi(0)| - 1 = 1$ and ends with $1$.

This digit word $01$ is the word that Labbé and Lepšová denote $W_{\max}$ for the Fibonacci
substitution, written there $a \mapsto ab$, $b \mapsto a$ with $a = 0$ and $b = 1$, and the
period $p = 2$.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, proof of Proposition 9.2 (`W_max = 01`). -/
public theorem lastLetterDigits_fibonacci :
    lastLetterDigits (fun a : Fin 2 => if a = 0 then [0, 1] else [0]) 2 1 = [0, 1] := by
  decide

/-- **Iterated letter images of a non-erasing map are nonempty.** If each letter has a
nonempty image under $\eta$, then every iterate of $\eta$ on a single letter is nonempty. -/
public theorem morphIterate_singleton_ne_nil {A : Type*} {η : A → List A} (hη : IsNonErasing η)
    (n : ℕ) (a : A) : morphIterate η n [a] ≠ [] := by
  induction n with
  | zero => simp [morphIterate_zero]
  | succ n ih =>
    obtain ⟨b, rest, hrest⟩ := List.exists_cons_of_ne_nil ih
    rw [morphIterate_succ, hrest]
    change morphExtend η ([b] ++ rest) ≠ []
    rw [morphExtend_append, morphExtend_singleton]
    simp [isNonErasing_iff.mp hη b]

namespace seedAutomaton_neutral_padding

-- The first block in the iterated image is obtained by taking digit zero first.
private theorem run_replicate_zero {A : Type*} {η : A → List A} (hη : IsNonErasing η)
    (n : ℕ) (a : A) :
    substitutionAutomaton η a (List.replicate n 0) = (morphIterate η n [a])[0]? := by
  induction n generalizing a with
  | zero => simp only [List.replicate_zero, substitutionAutomaton_nil, morphIterate_zero,
      List.getElem?_cons_zero]
  | succ n ih =>
    obtain ⟨b, rest, ha⟩ := List.exists_cons_of_ne_nil (isNonErasing_iff.mp hη a)
    have hsplit : morphExtend η [a] = [b] ++ rest := by rw [morphExtend_singleton, ha]; rfl
    rw [List.replicate_succ, substitutionAutomaton_cons, ha, List.getElem?_cons_zero,
      Option.bind_some, ih, morphIterate_getElem_eq_substitutionAutomaton_tail.iterate_split η
        hsplit]
    exact (List.getElem?_append_left (List.length_pos_iff.mpr
      (morphIterate_singleton_ne_nil hη n b))).symm

-- The last block is obtained by reading the last index of the current image before recursing.
private theorem run_lastLetterDigits {A : Type*} {η : A → List A} (hη : IsNonErasing η)
    (n : ℕ) (a : A) :
    substitutionAutomaton η a (lastLetterDigits η n a) = (morphIterate η n [a]).getLast? := by
  induction n generalizing a with
  | zero => rw [morphIterate_zero]; rfl
  | succ n ih =>
    have hne := isNonErasing_iff.mp hη a
    let b := (η a).getLast hne
    have hb : (η a).getLast? = some b := List.getLast?_eq_some_getLast hne
    obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hb
    have hsplit : morphExtend η [a] = pre ++ [b] := (morphExtend_singleton η a).trans hpre
    simp only [lastLetterDigits_succ_of_getLast? η n a b hb, substitutionAutomaton_cons,
      ← List.getLast?_eq_getElem?, hb, Option.bind_some, ih,
      morphIterate_getElem_eq_substitutionAutomaton_tail.iterate_split η hsplit,
      List.getLast?_append, List.getLast?_eq_some_getLast (morphIterate_singleton_ne_nil hη n b),
      Option.some_or]

end seedAutomaton_neutral_padding

/-- **Neutral words of the seed automaton.** Let $\eta$ be a substitution on an alphabet $A$,
and let $u : \mathbb{Z} \to A$ be a two-sided periodic point of $\eta$ whose least period is
$p$ and whose seed letters $u_{-1}$ and $u_0$ are growing ($|\eta^k(u_{-1})| \to \infty$ and
$|\eta^k(u_0)| \to \infty$ as $k \to \infty$). Let $\mathcal{A}_{\eta,s}$ be the automaton of
the seed $s = u_{-1}|u_0$, let $W_{\min} = 0^p$, and let
$W_{\max} = \mathrm{last}_{\eta,p}(u_{-1})$ be the digit word along last letters with $p$ steps
starting from $u_{-1}$. Then for every word $v$ of natural numbers and every $i \in \mathbb{N}$:
if $\mathcal{A}_{\eta,s}$ accepts $0v$, then it accepts $0\,W_{\min}^i\,v$ with the same output;
and if $\mathcal{A}_{\eta,s}$ accepts $1v$, then it accepts $1\,W_{\max}^i\,v$ with the same
output.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 7.1. -/
public theorem seedAutomaton_neutral_padding {A : Type*} (η : A → List A) (u : ℤ → A)
    (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (v : List ℕ) (i : ℕ) :
    ((seedAutomaton η (u (-1)) (u 0) (0 :: v)).isSome →
        seedAutomaton η (u (-1)) (u 0) (0 :: (List.replicate (i * p) 0 ++ v)) =
          seedAutomaton η (u (-1)) (u 0) (0 :: v)) ∧
      ((seedAutomaton η (u (-1)) (u 0) (1 :: v)).isSome →
        seedAutomaton η (u (-1)) (u 0)
            (1 :: ((List.replicate i (lastLetterDigits η p (u (-1)))).flatten ++ v)) =
          seedAutomaton η (u (-1)) (u 0) (1 :: v)) := by
  have hη := hu.1.isNonErasing
  have hper := hu.isTwoSidedPeriodicPoint
  have hzero : substitutionAutomaton η (u 0) (List.replicate p 0) = some (u 0) := by
    have hlen := List.length_pos_iff.mpr
      (morphIterate_singleton_ne_nil hη p (u 0))
    rw [seedAutomaton_neutral_padding.run_replicate_zero hη, List.getElem?_eq_getElem hlen]
    congr 1
    simpa using hper.2.1 1 0 (by simpa using hlen)
  have hone : substitutionAutomaton η (u (-1)) (lastLetterDigits η p (u (-1))) =
      some (u (-1)) := by
    have hlen := List.length_pos_iff.mpr
      (morphIterate_singleton_ne_nil hη p (u (-1)))
    have hlast : (morphIterate η p [u (-1)]).length - 1 <
        (morphIterate η p [u (-1)]).length := by omega
    rw [seedAutomaton_neutral_padding.run_lastLetterDigits hη, List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem hlast]
    congr 1
    simpa using hper.2.2 1 0 (by simpa using hlen)
  have repeat_loop (a : A) (w : List ℕ) (h : substitutionAutomaton η a w = some a) (j : ℕ) :
      substitutionAutomaton η a ((List.replicate j w).flatten ++ v) =
        substitutionAutomaton η a v := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc,
        substitutionAutomaton_admissibleSequence.run_append, h, Option.bind_some, ih]
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · simpa only [seedAutomaton_zero_cons, List.flatten_replicate_replicate] using
      repeat_loop (u 0) (List.replicate p 0) hzero i
  · simpa only [seedAutomaton_one_cons] using
      repeat_loop (u (-1)) (lastLetterDigits η p (u (-1))) hone i

/-- **An admissible expansion and its selected letter form a prefix.** For a letter map $\eta$
and an $x$-admissible sequence $(m_i,a_i)_{0 \le i \le k}$, the word
$\eta^k(m_k) \cdots \eta^0(m_0) a_0$ is a prefix of $\eta^{k+1}(x)$. -/
public theorem IsLetterAdmissibleSequence.expansion_prefix {A : Type*} (η : A → List A)
    (s : ℕ → List A × A) (k : ℕ) (x : A) (hs : IsLetterAdmissibleSequence η x s k) :
    ((List.range (k + 1)).reverse.map fun j => morphIterate η j (s j).1).flatten ++ [(s 0).2] <+:
      morphIterate η (k + 1) [x] := by
  induction k generalizing x with
  | zero =>
    simpa only [Nat.zero_add, List.range_one, List.reverse_singleton, List.map_singleton,
      List.flatten_singleton, morphIterate_succ_right, morphExtend_singleton,
      morphIterate_zero] using hs.2
  | succ k ih =>
    have hshort : IsLetterAdmissibleSequence η (s (k + 1)).2 s k :=
      ⟨fun i hi => hs.1 i (Nat.lt_succ_of_lt hi), hs.1 k k.lt_succ_self⟩
    have htop := morphIterate_prefix hs.2 η (k + 1)
    rw [morphIterate_append] at htop
    rw [morphIterate_succ_right, morphExtend_singleton]
    simp only [List.range_succ (n := k + 1), List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.flatten_cons, List.append_assoc]
    exact ((List.prefix_append_right_inj _).mpr (ih _ hshort)).trans htop

/-- **The right seed image at a multiple of the period.** If $u$ is a two-sided periodic
point of a letter map $\eta$ with period $p$ and $p \mid n$, then $\eta^n(u_0)$ is the
prefix of the right half of $u$ of length $|\eta^n(u_0)|$. -/
public theorem IsTwoSidedPeriodicPoint.iterate_right_seed {A : Type*} {η : A → List A}
    {u : ℤ → A} {p : ℕ} (hu : IsTwoSidedPeriodicPoint η u p) (n : ℕ) (hn : p ∣ n) :
    morphIterate η n [u 0] =
      (List.range (morphIterate η n [u 0]).length).map (fun j : ℕ => u j) := by
  obtain ⟨m, rfl⟩ := hn
  induction m with
  | zero => simp [morphIterate_zero, List.range_one]
  | succ m ih =>
    rw [Nat.mul_succ, morphIterate_add, ih]
    apply List.ext_getElem
    · simp
    · intro i hi _
      simpa only [List.getElem_map, List.getElem_range] using hu.2.1 _ i hi

/-- **The left seed image at a multiple of the period.** If `u` is a two-sided periodic
point of `η` with period `p` and `p ∣ k`, then the `k`-step image of the left seed is the
suffix of the left half of `u` of the same length. -/
public theorem IsTwoSidedPeriodicPoint.iterate_left_seed {A : Type*} {η : A → List A}
    {u : ℤ → A} {p : ℕ}
    (hu : IsTwoSidedPeriodicPoint η u p) (k : ℕ) (hk : p ∣ k) :
    morphIterate η k [u (-1)] =
      (List.range (morphIterate η k [u (-1)]).length).reverse.map
        (fun j : ℕ => u (-1 - (j : ℤ))) := by
  obtain ⟨m, rfl⟩ := hk
  induction m with
  | zero => simp [morphIterate_zero, List.range_one]
  | succ m ih =>
    rw [Nat.mul_succ, morphIterate_add, ih]
    apply List.ext_getElem
    · simp
    · intro i hi hj
      let l := morphIterate η p
        ((List.range (morphIterate η (p * m) [u (-1)]).length).reverse.map
          (fun j : ℕ => u (-1 - (j : ℤ))))
      have hidx : l.length - 1 - i < l.length := by dsimp only [l]; omega
      have hback : l.length - 1 - (l.length - 1 - i) = i := by dsimp only [l]; omega
      simpa only [l, hback, List.getElem_map, List.getElem_reverse, List.length_range,
        List.getElem_range] using hu.2.2 _ (l.length - 1 - i) hidx

/-- **Prefixes of the left seed image.** Let $\eta$ send each letter of an alphabet $A$ to a
finite word over $A$ and act on words by concatenation. Suppose $u : \mathbb{Z} \to A$ is a
two-sided periodic point of $\eta$ with period $p \ge 1$: $\eta^p$ maps each finite prefix of
$u_0 u_1 \cdots$ to a prefix of that same half and each finite suffix of $\cdots u_{-2} u_{-1}$
to a suffix of that half. Let $k$ be a nonnegative multiple of $p$ and put
$L = |\eta^k(u_{-1})|$. If $m$ is a prefix of $\eta^k(u_{-1})$, then the word
$(u_{i-L})_{0 \le i < |m|}$ equals $m$. -/
public theorem IsTwoSidedPeriodicPoint.left_prefix {A : Type*} {η : A → List A} {u : ℤ → A}
    {p k : ℕ} {m : List A} (hu : IsTwoSidedPeriodicPoint η u p) (hk : p ∣ k)
    (hm : m <+: morphIterate η k [u (-1)]) :
    (List.range m.length).map (fun i : ℕ => u ((i : ℤ) - (morphIterate η k [u (-1)]).length)) =
      m := by
  have himage := hu.iterate_left_seed k hk
  have hlen := hm.length_le
  apply List.ext_getElem
  · simp
  · intro i _ hi
    have he := hm.getElem hi
    rw [List.getElem_of_eq himage] at he
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range] at he
    simp only [List.getElem_map, List.getElem_range]
    rw [he]
    congr 1
    omega

private theorem length_flatten_map_reverse_range {A : Type*} (n : ℕ) (v : ℕ → List A) :
    ((List.range n).reverse.map v).flatten.length = ∑ j ∈ Finset.range n, (v j).length := by
  rw [List.length_flatten, List.map_map, List.map_reverse, List.sum_reverse_nat,
    ← List.sum_toFinset _ List.nodup_range]
  congr 1
  ext i
  simp

/-- **Quotient and remainder for positive Dumont–Thomas representations.** Let $\eta$ be a
substitution and let $u$ be a two-sided periodic point of $\eta$ with least period $p$ whose
seed letters $u_{-1}$ and $u_0$ are growing, that is, $|\eta^j(u_{-1})|$ and $|\eta^j(u_0)|$
tend to infinity with $j$. Let $N \ge 1$, let $k$ be a multiple of $p$, and let
$(m_i, a_i)_{0 \le i \le k-1}$ be a $u_0$-admissible sequence (admissible with respect to
$\eta$, with $m_{k-1} a_{k-1}$ a prefix of $\eta(u_0)$) such that the word
$m_{k-1} m_{k-2} \cdots m_{k-p}$ is nonempty and
$u_0 u_1 \cdots u_{N-1} = \eta^{k-1}(m_{k-1}) \cdots \eta^1(m_1) \eta^0(m_0)$. Put
$q = \sum_{j=0}^{k-p-1} |\eta^j(m_{j+p})|$ and $r = \sum_{j=0}^{p-1} |\eta^j(m_j)|$. Then
$r < |\eta^p(u_q)|$ and the letter of $\eta^p(u_q)$ at position $r$ (counting from $0$) is
$u_N$; the digit word $0\,|m_{k-1}|\,|m_{k-2}| \cdots |m_p|$ is the Dumont–Thomas complement
representation $\operatorname{rep}_u(q)$ of $q$ for $\eta$, $u$ and $p$; and the sequence
$(m_i, a_i)_{0 \le i \le p-1}$ is $u_q$-admissible.

The hypotheses on $N$, $k$ and $(m_i, a_i)$ say that $0\,|m_{k-1}| \cdots |m_0|$ is
$\operatorname{rep}_u(N)$; in the source, $q$ and $r$ are the $u$-quotient and the
$u$-remainder of $N$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 4.9 (with the `u`-quotient and `u`-remainder of
Section 4). -/
public theorem dumontThomasRep_quotient_remainder_pos {A : Type*} (η : A → List A)
    (u : ℤ → A) (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (N k : ℕ)
    (s : ℕ → List A × A) (hN : 1 ≤ N) (hk : p ∣ k)
    (hs : IsLetterAdmissibleSequence η (u 0) s (k - 1))
    (htop : ((List.range p).map fun t => (s (k - 1 - t)).1).flatten ≠ [])
    (hpre : (List.range N).map (fun j : ℕ => u j) =
      ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten) :
    (morphIterate η p [u (∑ j ∈ Finset.range (k - p),
        (morphIterate η j (s (j + p)).1).length : ℕ)])[
        ∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length]? = some (u N) ∧
      IsDumontThomasRep η u p
        (∑ j ∈ Finset.range (k - p), (morphIterate η j (s (j + p)).1).length : ℕ)
        (0 :: (List.range (k - p)).reverse.map fun j => (s (j + p)).1.length) ∧
      IsLetterAdmissibleSequence η
        (u (∑ j ∈ Finset.range (k - p), (morphIterate η j (s (j + p)).1).length : ℕ)) s (p - 1)
    := by
  let t := fun j => s (j + p)
  let b := k - p
  let q := ∑ j ∈ Finset.range b, (morphIterate η j (t j).1).length
  let r := ∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length
  change (morphIterate η p [u q])[r]? = some (u N) ∧
    IsDumontThomasRep η u p q (0 :: (List.range b).reverse.map fun j => (t j).1.length) ∧
    IsLetterAdmissibleSequence η (u q) s (p - 1)
  have hper := hu.isTwoSidedPeriodicPoint
  have hp : 0 < p := hper.one_le
  have hkpos : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hpre
    omega
  have hpk : p ≤ k := Nat.le_of_dvd hkpos hk
  have terminal {w v : List A} {a : A} (h : w ++ [a] <+: v) : v[w.length]? = some a := by
    obtain ⟨more, rfl⟩ := h
    rw [List.getElem?_append_left (by simp), List.getElem?_concat_length]
  have seed_prefix (n : ℕ) (hd : p ∣ n) (hn : 0 < n) (v : ℕ → List A × A)
      (hv : IsLetterAdmissibleSequence η (u 0) v (n - 1)) :
      ((List.range n).reverse.map fun j => morphIterate η j (v j).1).flatten ++ [(v 0).2] <+:
        (List.range (morphIterate η n [u 0]).length).map (fun j : ℕ => u j) := by
    rw [← hper.iterate_right_seed n hd]
    simpa only [Nat.sub_add_cancel hn] using
      IsLetterAdmissibleSequence.expansion_prefix η v (n - 1) (u 0) hv
  have seed_terminal {w : List A} {n : ℕ} {a : A}
      (h : w ++ [a] <+: (List.range n).map (fun j : ℕ => u j)) : u (w.length : ℕ) = a := by
    have hi : w.length < n := Nat.lt_of_succ_le (by simpa using h.length_le)
    simpa only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq]
      using terminal h
  have hNletter : (s 0).2 = u N := by
    have h := seed_prefix k hk hkpos s hs
    rw [← hpre] at h
    simpa only [List.length_map, List.length_range] using (seed_terminal h).symm
  -- Removing one period leaves either the empty expansion or a shorter positive one.
  have htrunc :
      IsDumontThomasRep η u p q (0 :: (List.range b).reverse.map fun j => (t j).1.length) ∧
        IsLetterAdmissibleSequence η (u q) s (p - 1) := by
    by_cases heq : k = p
    · have hb : b = 0 := Nat.sub_eq_zero_of_le heq.le
      have hq : q = 0 := by simp [q, hb]
      refine ⟨?_, ?_⟩
      · simpa only [hq, hb, Nat.cast_zero, List.range_zero, List.reverse_nil, List.map_nil] using
          isDumontThomasRep_zero η u p
      · simpa only [hq, heq, Nat.cast_zero] using hs
    have hb : 0 < b := Nat.sub_pos_of_lt (lt_of_le_of_ne hpk (Ne.symm heq))
    have hd : p ∣ b := Nat.dvd_sub hk (dvd_refl p)
    have hpb : p ≤ b := Nat.le_of_dvd hb hd
    have ht : IsLetterAdmissibleSequence η (u 0) t (b - 1) := by
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa only [t, Nat.add_right_comm i p 1] using hs.1 (i + p) (by dsimp [b] at hi; omega)
      · simpa only [t, show b - 1 + p = k - 1 by dsimp [b]; omega] using hs.2
    let w := ((List.range b).reverse.map fun j => morphIterate η j (t j).1).flatten
    have hw : w.length = q := length_flatten_map_reverse_range b _
    have hqpre := seed_prefix b hd hb t ht
    change w ++ [(t 0).2] <+: _ at hqpre
    have hlet : (s p).2 = u q := by
      simpa only [hw, t, Nat.zero_add] using (seed_terminal hqpre).symm
    have hwpre : (List.range q).map (fun j : ℕ => u j) = w := by
      apply List.ext_getElem
      · simp [hw]
      · intro i _ hi
        have h := ((List.prefix_append w [(t 0).2]).trans hqpre).getElem hi
        simpa only [List.getElem_map, List.getElem_range] using h.symm
    have htop' : ((List.range p).map fun i => (t (b - 1 - i)).1).flatten ≠ [] := by
      convert htop using 2
      apply List.map_congr_left
      intro i hi
      have := List.mem_range.mp hi
      simp only [t, show b - 1 - i + p = k - 1 - i by dsimp [b] at hpb ⊢; omega]
    have hqpos : 1 ≤ q := by
      rw [← hw]
      obtain ⟨_, hmem, hne⟩ := List.flatten_ne_nil_iff.mp htop'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hmem
      let j := b - 1 - i
      have hj : j < b := by dsimp [j]; omega
      obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil hne
      have hfirst : [c] <+: (t j).1 := ⟨cs, hcs.symm⟩
      have hlen := (morphIterate_prefix hfirst η j).length_le
      have hc := List.length_pos_iff.mpr
        (morphIterate_singleton_ne_nil hu.1.isNonErasing j c)
      exact List.length_pos_iff.mpr (List.flatten_ne_nil_iff.mpr
        ⟨_, List.mem_map.mpr ⟨j, List.mem_reverse.mpr (List.mem_range.mpr hj), rfl⟩,
          List.length_pos_iff.mp (hc.trans_le hlen)⟩)
    refine ⟨IsDumontThomasRep.of_pos hqpos hd ht htop' hwpre, ?_⟩
    refine ⟨fun i hi => hs.1 i (by omega), ?_⟩
    simpa only [Nat.sub_add_cancel hp, hlet] using hs.1 (p - 1) (by dsimp [b] at hb; omega)
  refine ⟨?_, htrunc⟩
  have h := IsLetterAdmissibleSequence.expansion_prefix η s (p - 1) (u q) htrunc.2
  rw [Nat.sub_add_cancel hp] at h
  dsimp only [r]
  rw [← hNletter, ← length_flatten_map_reverse_range p (fun j => morphIterate η j (s j).1)]
  exact terminal h

/-- **The complement radix order.** For finite words $w$ and $w'$ over $\mathbb{N}$, write
$|w|$ for the length of $w$. Then $w \prec w'$ holds exactly in the following three cases:
$w$ starts with $1$ and $w'$ starts with $0$; both words start with $0$, and either
$|w| < |w'|$, or $|w| = |w'|$ and $w$ is lexicographically smaller than $w'$ (radix order);
both words start with $1$, and either $|w| > |w'|$, or $|w| = |w'|$ and $w$ is
lexicographically smaller than $w'$ (reversed radix order). In particular, a word that does
not start with $0$ or $1$ is never related to any word.

On the words starting with $0$ or $1$ this is the order $\prec$ of the paper.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Section 8 (definition of the total order `≺`). -/
public def ComplementRadixLT (w w' : List ℕ) : Prop :=
  (w.head? = some 1 ∧ w'.head? = some 0) ∨
    (w.head? = some 0 ∧ w'.head? = some 0 ∧
      (w.length < w'.length ∨ (w.length = w'.length ∧ w < w'))) ∨
    (w.head? = some 1 ∧ w'.head? = some 1 ∧
      (w'.length < w.length ∨ (w.length = w'.length ∧ w < w')))

/-- **Examples of the complement radix order.** In the complement radix order $\prec$ on
finite words over $\mathbb{N}$, $111 \prec 10$, $10 \prec 1$, $1 \prec 0$, $0 \prec 00$,
$00 \prec 01$ and $01 \prec 000$. These are the consecutive comparisons in the chain
$\cdots \prec 111 \prec 10 \prec 1 \prec 0 \prec 00 \prec 01 \prec 000$ given in the paper.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 8 (example after the definition of `≺`). -/
public theorem complementRadixLT_examples :
    ComplementRadixLT [1, 1, 1] [1, 0] ∧ ComplementRadixLT [1, 0] [1] ∧
      ComplementRadixLT [1] [0] ∧ ComplementRadixLT [0] [0, 0] ∧
      ComplementRadixLT [0, 0] [0, 1] ∧ ComplementRadixLT [0, 1] [0, 0, 0] := by
  simp only [ComplementRadixLT]
  refine ⟨by simp, by simp, by simp, by simp, ?_, by simp⟩
  simp only [List.head?_cons, List.length_cons, List.length_nil]
  exact Or.inr (Or.inl ⟨trivial, trivial,
    Or.inr ⟨trivial, List.Lex.cons (List.Lex.rel Nat.zero_lt_one)⟩⟩)

/-- **The Dumont–Thomas image language.** Let $\eta$ send each letter of an alphabet $A$ to a
finite word over $A$, let $u : \mathbb{Z} \to A$ and let $p \in \mathbb{N}$. Write
$\mathcal{A}_{\eta,s}$ for the seed automaton of $\eta$ with seed $s = u_{-1} | u_0$, and
$W_{\max}$ for the digit word obtained by following the last letter from $u_{-1}$ for at most
$p$ steps: at a letter $c$ it records $|\eta(c)| - 1$ and moves to the last letter of
$\eta(c)$, stopping early if $\eta(c)$ is empty. The language is the set of finite words $w$
over $\mathbb{N}$ such that $|w| = \ell p + 1$ for some $\ell \in \mathbb{N}$, $w$ is accepted
by $\mathcal{A}_{\eta,s}$, $w$ does not start with the word $0 0^p$, and $w$ does not start
with the word $1 W_{\max}$.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 8.3 and Theorem 8.4. -/
public def dumontThomasLanguage {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ) :
    Set (List ℕ) :=
  {w | (∃ ℓ : ℕ, w.length = ℓ * p + 1) ∧ (seedAutomaton η (u (-1)) (u 0) w).isSome ∧
    ¬ (0 :: List.replicate p 0) <+: w ∧ ¬ (1 :: lastLetterDigits η p (u (-1))) <+: w}

/-- **Membership in the Dumont–Thomas image language.** Let $\eta$ send each letter of an
alphabet $A$ to a finite word over $A$, let $u : \mathbb{Z} \to A$ and $p \in \mathbb{N}$, and
let $\mathcal{A}_{\eta,s}$ be the automaton of the seed $s = u_{-1}|u_0$. A word $w$ of natural
numbers lies in the image language of $\eta$, $u$ and $p$ if and only if the length of $w$ is
$\ell p + 1$ for some $\ell \in \mathbb{N}$, $\mathcal{A}_{\eta,s}$ accepts $w$, $w$ does not
start with $0\,0^p$, and $w$ does not start with $1\,\mathrm{last}_{\eta,p}(u_{-1})$, where
$\mathrm{last}_{\eta,p}(u_{-1})$ is the digit word along last letters with $p$ steps starting
from $u_{-1}$.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Lemma 8.3. -/
public theorem mem_dumontThomasLanguage {A : Type*} (η : A → List A) (u : ℤ → A) (p : ℕ)
    (w : List ℕ) :
    w ∈ dumontThomasLanguage η u p ↔
      (∃ ℓ : ℕ, w.length = ℓ * p + 1) ∧ (seedAutomaton η (u (-1)) (u 0) w).isSome ∧
        ¬ (0 :: List.replicate p 0) <+: w ∧ ¬ (1 :: lastLetterDigits η p (u (-1))) <+: w :=
  Iff.rfl


private theorem substitutionAutomaton_isSome_iff_of_uniform_two {A : Type*}
    (ψ : A → List A) (hψ : ∀ a, (ψ a).length = 2) (b : A) (w : List ℕ) :
    (substitutionAutomaton ψ b w).isSome ↔ ∀ d ∈ w, d < 2 := by
  induction w generalizing b with
  | nil => simp [substitutionAutomaton_nil]
  | cons d w ih =>
    rw [substitutionAutomaton_cons, List.forall_mem_cons]
    by_cases hd : d < 2
    · have hidx : d < (ψ b).length := by simpa only [hψ] using hd
      simp [List.getElem?_eq_getElem hidx, ih, hd]
    · have hidx : (ψ b).length ≤ d := by rw [hψ]; omega
      simp [List.getElem?_eq_none hidx, hd]

/-- **Binary image-language membership for length-two substitutions.** For any letter map `ψ`
with all images of length two and any two-sided word `β`, at period parameter one the image
language consists of nonempty binary words with neither `00` nor `11` as a prefix. -/
public theorem mem_dumontThomasLanguage_iff_of_uniform_two {A : Type*}
    (ψ : A → List A) (hψ : ∀ a, (ψ a).length = 2) (β : ℤ → A) (w : List ℕ) :
    w ∈ dumontThomasLanguage ψ β 1 ↔
      w ≠ [] ∧ (∀ d ∈ w, d < 2) ∧ ¬ [0, 0] <+: w ∧ ¬ [1, 1] <+: w := by
  have hlast : lastLetterDigits ψ 1 (β (-1)) = [1] := by
    have hne : ψ (β (-1)) ≠ [] := by intro h; simpa [h] using hψ (β (-1))
    rw [lastLetterDigits_succ_of_getLast? ψ 0 _ _ (List.getLast?_eq_some_getLast hne),
      hψ, lastLetterDigits_zero]
  rw [mem_dumontThomasLanguage, hlast]
  cases w with
  | nil => simp [seedAutomaton_nil]
  | cons d w =>
    rcases d with _ | _ | d
    · simp [seedAutomaton_zero_cons, substitutionAutomaton_isSome_iff_of_uniform_two ψ hψ]
    · simp [seedAutomaton_one_cons, substitutionAutomaton_isSome_iff_of_uniform_two ψ hψ]
    · simp [seedAutomaton]

/-- **Two's complement value.** For a word $w = w_{k-1} \cdots w_0$ of natural numbers,
written with $w_{k-1}$ first, the two's complement value is the integer
$\mathrm{val}_{2c}(w) = \sum_{i<k} w_i 2^i - w_{k-1} 2^k$; the empty word has value $0$.
For a binary word (all digits in $\{0, 1\}$) this is the usual two's complement value.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Section 9.1. -/
public def twosComplementValue (w : List ℕ) : ℤ :=
  (∑ i ∈ Finset.range w.length, (w.reverse.getD i 0 : ℤ) * 2 ^ i) -
    (w.headD 0 : ℤ) * 2 ^ w.length

/-- **Two's complement values of small words.** The two's complement values $\mathrm{val}_{2c}$
of the binary words $1$, $10$, $101$ and $011$ (most significant digit first) are $-1$, $-2$, $-3$
and $3$ respectively.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 9.1 (table of `rep_{2c}`). -/
public theorem twosComplementValue_examples :
    twosComplementValue [1] = -1 ∧ twosComplementValue [1, 0] = -2 ∧
      twosComplementValue [1, 0, 1] = -3 ∧ twosComplementValue [0, 1, 1] = 3 := by
  decide


-- Splitting off the most significant digit leaves its negative contribution.
private theorem twosComplementValue_cons (d : ℕ) (v : List ℕ) :
    twosComplementValue (d :: v) =
      (∑ i ∈ Finset.range v.length, (v.reverse.getD i 0 : ℤ) * 2 ^ i) -
        (d : ℤ) * 2 ^ v.length := by
  simp only [twosComplementValue, List.length_cons, List.reverse_cons, List.headD_cons,
    Finset.sum_range_succ]
  have hlast : (v.reverse ++ [d]).getD v.length 0 = d := by
    rw [← List.length_reverse (as := v), List.getD_eq_getElem?_getD, List.getElem?_concat_length]
    rfl
  have hsum : (∑ i ∈ Finset.range v.length, ((v.reverse ++ [d]).getD i 0 : ℤ) * 2 ^ i) =
      ∑ i ∈ Finset.range v.length, (v.reverse.getD i 0 : ℤ) * 2 ^ i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hidx : i < v.reverse.length := by simpa using Finset.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hidx,
      ← List.getD_eq_getElem?_getD]
  rw [hlast, hsum, pow_succ]
  ring

private theorem twosComplementValue_cons_digit_lengths (d k : ℕ) (f : ℕ → ℕ) :
    twosComplementValue (d :: (List.range k).reverse.map f) =
      (∑ j ∈ Finset.range k, (f j : ℤ) * 2 ^ j) - (d : ℤ) * 2 ^ k := by
  rw [twosComplementValue_cons, List.length_map, List.length_reverse, List.length_range,
    ← List.map_reverse, List.reverse_reverse]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h : j < k := Finset.mem_range.mp hj
  simp [List.getD_eq_getElem?_getD, List.getElem?_range h]

/-- **The binary value of a Dumont–Thomas representation.** For a letter map `ψ` with all images
of length two, a Dumont–Thomas representation of `n` for `ψ`, a two-sided word `β`, and any
period parameter `p` has two's complement value `n`. -/
public theorem IsDumontThomasRep.twosComplementValue_eq_of_uniform_two {A : Type*}
    {ψ : A → List A} (hψ : ∀ a, (ψ a).length = 2) {β : ℤ → A} {p : ℕ} {n : ℤ}
    {w : List ℕ} (hw : IsDumontThomasRep ψ β p n w) : twosComplementValue w = n := by
  have hlength (k : ℕ) (s : ℕ → List A × A) :
      (((List.range k).reverse.map fun j => morphIterate ψ j (s j).1).flatten.length : ℤ) =
        ∑ j ∈ Finset.range k, ((s j).1.length : ℤ) * 2 ^ j := by
    rw [length_flatten_map_reverse_range]
    simp only [morphIterate_length_of_uniform hψ, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_comm]
  rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨N, k, s, -, rfl, -, -, -, h, rfl⟩ |
    ⟨N, k, s, -, rfl, -, hle, -, -, h, rfl⟩
  · decide
  · exact twosComplementValue_examples.1
  · have hv := congrArg (fun l : List A => (l.length : ℤ)) h
    simp only [List.length_map, List.length_range, hlength] at hv
    simpa only [twosComplementValue_cons_digit_lengths, Nat.cast_zero, zero_mul, sub_zero]
      using hv.symm
  · have hv := congrArg (fun l : List A => (l.length : ℤ)) h
    have hL : (morphIterate ψ k [β (-1)]).length = 2 ^ k := by
      simp only [morphIterate_length_of_uniform hψ, List.length_singleton, mul_one]
    rw [List.length_map, List.length_range, hlength, Nat.cast_sub hle, hL, Nat.cast_pow,
      Nat.cast_ofNat] at hv
    rw [twosComplementValue_cons_digit_lengths, ← hv, Nat.cast_one, one_mul]
    omega

/-- **Fibonacci complement value.** Let $(F_i)_{i \ge 0}$ be the Fibonacci numbers with
$F_0 = 1$, $F_1 = 2$ and $F_{i+2} = F_{i+1} + F_i$. The Fibonacci complement value of a word
$w = w_{k-1} \cdots w_1 w_0$ of natural numbers, written most significant digit first, is the
integer $\operatorname{val}_{\mathcal{F}c}(w) = \sum_{i=0}^{k-1} w_i F_i - w_{k-1} F_k$ when
$k \ge 1$, and $0$ when $w$ is empty.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Section 9.2. -/
public def fibonacciComplementValue (w : List ℕ) : ℤ :=
  (∑ i ∈ Finset.range w.length, (w.reverse.getD i 0 : ℤ) * (Nat.fib (i + 2) : ℤ)) -
    (w.headD 0 : ℤ) * (Nat.fib (w.length + 2) : ℤ)

/-- **Values of small Fibonacci complement words.** The Fibonacci complement values of the
digit words $1$, $100$, $001$ and $010$ (most significant digit first) are $-1$, $-2$, $1$ and
$2$, respectively.

Source: Labbé and Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*, INTEGERS 24
(2024), Article A112, Section 9.2. -/
public theorem fibonacciComplementValue_examples :
    fibonacciComplementValue [1] = -1 ∧ fibonacciComplementValue [1, 0, 0] = -2 ∧
      fibonacciComplementValue [0, 0, 1] = 1 ∧ fibonacciComplementValue [0, 1, 0] = 2 := by
  decide

end

end MetaMathlibExt
