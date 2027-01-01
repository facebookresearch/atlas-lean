/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.PCP
public import CSLibExt.TheoryOfComputation.MultiTapeInfiniteWords
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic.FinCases

/-!
# The two-tape automaton of a prefix Post correspondence instance

The prefix Post correspondence problem and the three-state, two-tape automaton built from one of
its instances, whose state `X` is universal exactly when the instance has no solution.

An instance is a list `P` of dominoes `(u₁, v₁), …, (uₙ, vₙ)` with both words nonempty, over a
finite alphabet `B`; the index `k + 1` of the page is the element `k` of `Fin P.length`. The
solutions themselves are defined for every list of dominoes. The automaton reads an index on its
first tape and a word over `B ∪ {#}` on its second, with `B ∪ {#}` written `Option B` and the
new symbol `#` written `none`. The equivalence between universality of the state `X` and the
absence of a prefix solution is the wanted statement `isUniversal_prefixPCPAutomaton_iff` of
`WantedExt.TheoryOfComputation.PrefixPCPAutomatonWanted`.

Source: T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape
automata*, in *Mathematical Foundations of Computer Science 2014*, Lecture Notes in Computer
Science 8634, pp. 352–364, Springer, 2014, doi:10.1007/978-3-662-44522-8_30 (not read;
unverified), read in arXiv:1401.0705v2, whose numbering is used: §2.2, p. 3, and Theorem 2.5
with its proof, p. 4.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.Post

variable {α : Type*}

/-- **Solutions of the prefix Post correspondence problem.** Let $P$ be a list of dominoes
$(u_1, v_1), \dots, (u_n, v_n)$, whose indices $1, \dots, n$ are the elements of `Fin P.length`.
A pair of index words $s = i_1 \cdots i_m$ and $t = j_1 \cdots j_k$ is a prefix solution of $P$
when both words are nonempty, one of them extends the other, and the top word
$u_{i_1} \cdots u_{i_m}$ of the dominoes indexed by $s$ equals the bottom word
$v_{j_1} \cdots v_{j_k}$ of the dominoes indexed by $t$.

Source: T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape
automata*, arXiv:1401.0705v2, §2.2, p. 3. -/
def IsPrefixSolution (P : List (Domino α)) (s t : List (Fin P.length)) : Prop :=
  s ≠ [] ∧ t ≠ [] ∧ (s <+: t ∨ t <+: s) ∧ top (s.map P.get) = bottom (t.map P.get)

/-- **The prefix Post correspondence problem.** A list $P$ of dominoes is a solvable instance of
the prefix Post correspondence problem when it has a prefix solution: two nonempty index words,
one extending the other, such that the top word of the dominoes indexed by the first equals
the bottom word of the dominoes indexed by the second. It is stated for every list of dominoes;
the instances of the problem are the lists with nonempty words over a finite alphabet.

Source: T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape
automata*, arXiv:1401.0705v2, §2.2, p. 3. -/
def PrefixPCP (P : List (Domino α)) : Prop :=
  ∃ s t, IsPrefixSolution P s t

end Cslib.Decidability.Post

namespace Cslib.MultiTapeInfiniteWordsWanted

open Cslib.Decidability.Post

/-- **States of the automaton of a prefix Post correspondence instance.** The automaton has the
three states $X$, $U$ and $V$.

Source: T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape
automata*, arXiv:1401.0705v2, proof of Theorem 2.5, p. 4. -/
inductive PrefixPCPState where
  /-- The state $X$. -/
  | X
  /-- The state $U$. -/
  | U
  /-- The state $V$. -/
  | V

/-- **The three states form a finite type.**

Source: derived here. -/
instance instFinitePrefixPCPState : Finite PrefixPCPState :=
  Finite.of_surjective (fun i : Fin 3 => ![PrefixPCPState.X, .U, .V] i) fun q => by
    cases q
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- **Tape alphabets of the automaton of a prefix Post correspondence instance.** For $n$
dominoes over an alphabet $B$, the first tape reads the indices $A_1 = \{1, \dots, n\}$, written
`Fin n`, and the second reads $A_2 = B \cup \{\#\}$ for a new symbol $\#$, written `Option B`
with $\#$ the element `none`.

Source: T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape
automata*, arXiv:1401.0705v2, proof of Theorem 2.5, p. 4. -/
abbrev prefixPCPAlphabet (n : ℕ) (B : Type) : Fin 2 → Type :=
  ![Fin n, Option B]

/-- **The tape alphabets are finite** when $B$ is finite.

Source: derived here. -/
instance instFinitePrefixPCPAlphabet (n : ℕ) (B : Type) [Finite B] (k : Fin 2) :
    Finite (prefixPCPAlphabet n B k) := by
  fin_cases k
  · exact inferInstanceAs (Finite (Fin n))
  · exact inferInstanceAs (Finite (Option B))

/-- **Transition labels.** For an index $i$ and a word $w$ over $A_2$, the label $i \mid w$ gives
the first tape the one-letter word $i$ and the second tape the word $w$.

Source: T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape
automata*, arXiv:1401.0705v2, §2.1, p. 2, and Theorem 2.5 with its proof, p. 4. -/
def prefixPCPLabel {n : ℕ} {B : Type} (i : Fin n) (w : List (Option B)) :
    (k : Fin 2) → List (prefixPCPAlphabet n B k) :=
  fun k => Fin.cases (motive := fun k => List (prefixPCPAlphabet n B k)) [i]
    (fun j => Fin.cases (motive := fun j => List (prefixPCPAlphabet n B j.succ)) w
      (fun e => e.elim0) j) k

/-- **The first tape of a label** is the one-letter word of its index.

Source: derived here. -/
@[simp]
theorem prefixPCPLabel_zero {n : ℕ} {B : Type} (i : Fin n) (w : List (Option B)) :
    prefixPCPLabel i w 0 = [i] :=
  rfl

/-- **The second tape of a label** is its word over $A_2$.

Source: derived here. -/
@[simp]
theorem prefixPCPLabel_one {n : ℕ} {B : Type} (i : Fin n) (w : List (Option B)) :
    prefixPCPLabel i w 1 = w :=
  rfl

/-- **Transitions of the automaton of a prefix Post correspondence instance.** Let $P$ be a list
of dominoes $(u_1, v_1), \dots, (u_n, v_n)$ over $B$, with the words over $B$ read as words over
$A_2$. For every index $i$, the transitions are:
$X \xrightarrow{i \mid u_i} U$ and $U \xrightarrow{i \mid u_i} U$;
$X \xrightarrow{i \mid v_i} V$ and $V \xrightarrow{i \mid v_i} V$;
$U \xrightarrow{i \mid w} X$ for every nonempty word $w$ over $A_2$ that is not longer than
$u_i$, is not a prefix of $u_i$ and does not begin with $\#$;
$X \xrightarrow{i \mid w} X$ for every nonempty word $w$ over $A_2$ that is not longer than
$u_i$ and is not a prefix of $u_i$;
$V \xrightarrow{i \mid w} X$ for every nonempty word $w$ over $A_2$ that is not longer than
$v_i$, is not a prefix of $v_i$ and does not begin with $\#$;
$X \xrightarrow{i \mid w} X$ for every nonempty word $w$ over $A_2$ that is not longer than
$v_i$ and is not a prefix of $v_i$.

Source: T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape
automata*, arXiv:1401.0705v2, proof of Theorem 2.5, transitions (1)–(6), p. 4. -/
inductive PrefixPCPTransition {B : Type} (P : List (Domino B)) :
    PrefixPCPState → PrefixPCPState →
      ((k : Fin 2) → List (prefixPCPAlphabet P.length B k)) → Prop
  /-- The transition $X \xrightarrow{i \mid u_i} U$. -/
  | xu (i : Fin P.length) :
      PrefixPCPTransition P .X .U (prefixPCPLabel i ((P.get i).1.map some))
  /-- The transition $U \xrightarrow{i \mid u_i} U$. -/
  | uu (i : Fin P.length) :
      PrefixPCPTransition P .U .U (prefixPCPLabel i ((P.get i).1.map some))
  /-- The transition $X \xrightarrow{i \mid v_i} V$. -/
  | xv (i : Fin P.length) :
      PrefixPCPTransition P .X .V (prefixPCPLabel i ((P.get i).2.map some))
  /-- The transition $V \xrightarrow{i \mid v_i} V$. -/
  | vv (i : Fin P.length) :
      PrefixPCPTransition P .V .V (prefixPCPLabel i ((P.get i).2.map some))
  /-- The transition $U \xrightarrow{i \mid w} X$, for a nonempty word $w$ over $A_2$ that is not
  longer than $u_i$, is not a prefix of $u_i$ and does not begin with $\#$. -/
  | ux (i : Fin P.length) (w : List (Option B)) (hne : w ≠ [])
      (hlen : w.length ≤ (P.get i).1.length) (hpre : ¬w <+: (P.get i).1.map some)
      (hhead : w.head? ≠ some none) :
      PrefixPCPTransition P .U .X (prefixPCPLabel i w)
  /-- The transition $X \xrightarrow{i \mid w} X$, for a nonempty word $w$ over $A_2$ that is not
  longer than $u_i$ and is not a prefix of $u_i$. -/
  | xxu (i : Fin P.length) (w : List (Option B)) (hne : w ≠ [])
      (hlen : w.length ≤ (P.get i).1.length) (hpre : ¬w <+: (P.get i).1.map some) :
      PrefixPCPTransition P .X .X (prefixPCPLabel i w)
  /-- The transition $V \xrightarrow{i \mid w} X$, for a nonempty word $w$ over $A_2$ that is not
  longer than $v_i$, is not a prefix of $v_i$ and does not begin with $\#$. -/
  | vx (i : Fin P.length) (w : List (Option B)) (hne : w ≠ [])
      (hlen : w.length ≤ (P.get i).2.length) (hpre : ¬w <+: (P.get i).2.map some)
      (hhead : w.head? ≠ some none) :
      PrefixPCPTransition P .V .X (prefixPCPLabel i w)
  /-- The transition $X \xrightarrow{i \mid w} X$, for a nonempty word $w$ over $A_2$ that is not
  longer than $v_i$ and is not a prefix of $v_i$. -/
  | xxv (i : Fin P.length) (w : List (Option B)) (hne : w ≠ [])
      (hlen : w.length ≤ (P.get i).2.length) (hpre : ¬w <+: (P.get i).2.map some) :
      PrefixPCPTransition P .X .X (prefixPCPLabel i w)

/-- Every transition is labelled by an index and a word of length at most the total length of
the words of the instance. -/
private theorem exists_label_of_transition {B : Type} (P : List (Domino B))
    {q r : PrefixPCPState} {f : (k : Fin 2) → List (prefixPCPAlphabet P.length B k)}
    (h : PrefixPCPTransition P q r f) :
    ∃ i : Fin P.length, ∃ w : List (Option B),
      w.length ≤ (P.map fun d => d.1.length + d.2.length).sum ∧ f = prefixPCPLabel i w := by
  have hb : ∀ i : Fin P.length,
      (P.get i).1.length + (P.get i).2.length ≤ (P.map fun d => d.1.length + d.2.length).sum :=
    fun i => List.le_sum_of_mem (List.mem_map.mpr ⟨P.get i, List.get_mem P i, rfl⟩)
  cases h with
  | xu i => exact ⟨i, _, by rw [List.length_map]; have := hb i; omega, rfl⟩
  | uu i => exact ⟨i, _, by rw [List.length_map]; have := hb i; omega, rfl⟩
  | xv i => exact ⟨i, _, by rw [List.length_map]; have := hb i; omega, rfl⟩
  | vv i => exact ⟨i, _, by rw [List.length_map]; have := hb i; omega, rfl⟩
  | ux i w _ hlen _ _ => exact ⟨i, w, by have := hb i; omega, rfl⟩
  | xxu i w _ hlen _ => exact ⟨i, w, by have := hb i; omega, rfl⟩
  | vx i w _ hlen _ _ => exact ⟨i, w, by have := hb i; omega, rfl⟩
  | xxv i w _ hlen _ => exact ⟨i, w, by have := hb i; omega, rfl⟩

/-- **The two-tape automaton of a prefix Post correspondence instance.** Let $P$ be a list of
dominoes $(u_1, v_1), \dots, (u_n, v_n)$ with nonempty words over a finite alphabet $B$. Its
automaton is the $2$-tape automaton on the alphabet $A_1 \times A_2$, with
$A_1 = \{1, \dots, n\}$ and $A_2 = B \cup \{\#\}$, whose states are $X$, $U$ and $V$ and whose
transitions are those of `PrefixPCPTransition P`.

Source: T. Jolivet and J. Kari, *Undecidable properties of self-affine sets and multi-tape
automata*, arXiv:1401.0705v2, proof of Theorem 2.5, p. 4. -/
def prefixPCPAutomaton {B : Type} [Finite B] (P : List (Domino B)) (hP : NonemptyWords P) :
    MultiTapeAutomaton 2 (prefixPCPAlphabet P.length B) PrefixPCPState where
  trans := {t | PrefixPCPTransition P t.1 t.2.1 t.2.2}
  trans_finite := by
    refine (Set.finite_univ.prod (Set.finite_univ.prod
      (((Set.finite_univ (α := Fin P.length)).prod (List.finite_length_le (Option B)
        (P.map fun d => d.1.length + d.2.length).sum)).image
          fun p => prefixPCPLabel p.1 p.2))).subset ?_
    rintro ⟨q, r, f⟩ h
    obtain ⟨i, w, hw, rfl⟩ := exists_label_of_transition P h
    exact ⟨Set.mem_univ _, Set.mem_univ _, ⟨(i, w), ⟨Set.mem_univ _, hw⟩, rfl⟩⟩
  trans_nonempty := by
    rintro ⟨q, r, f⟩ h k
    have hne : ∀ i : Fin P.length, (P.get i).1 ≠ [] ∧ (P.get i).2 ≠ [] :=
      fun i => hP _ (List.get_mem P i)
    obtain ⟨i, w, hw, rfl⟩ : ∃ (i : Fin P.length) (w : List (Option B)),
        w ≠ [] ∧ f = prefixPCPLabel i w := by
      cases h with
      | xu i => exact ⟨i, _, by simpa using (hne i).1, rfl⟩
      | uu i => exact ⟨i, _, by simpa using (hne i).1, rfl⟩
      | xv i => exact ⟨i, _, by simpa using (hne i).2, rfl⟩
      | vv i => exact ⟨i, _, by simpa using (hne i).2, rfl⟩
      | ux i w hw _ _ _ => exact ⟨i, w, hw, rfl⟩
      | xxu i w hw _ _ => exact ⟨i, w, hw, rfl⟩
      | vx i w hw _ _ _ => exact ⟨i, w, hw, rfl⟩
      | xxv i w hw _ _ => exact ⟨i, w, hw, rfl⟩
    fin_cases k
    · exact List.cons_ne_nil i []
    · exact hw

end Cslib.MultiTapeInfiniteWordsWanted
