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

public import Cslib.Computability.Languages.RegularLanguage

/-!
# The pumping lemma for regular languages

This file lifts the automaton-level pumping lemma to a language-level interface and packages its
contrapositive as a reusable criterion for proving that a language is not regular.

## Main definitions

* `Cslib.Language.pump`: repeat the middle part of a word decomposition.
* `Cslib.Language.IsPumpingLength`: a natural number is a pumping length for a language.

## Main results

* `Cslib.Language.IsRegular.exists_isPumpingLength`: every regular language has a pumping length.
* `Cslib.Language.not_isRegular_of_pumping`: a language is not regular if every proposed pumping
  length admits a word for which every legal decomposition can be pumped outside the language.
-/

@[expose] public section

namespace Cslib.Language

open scoped Computability

variable {Symbol : Type*}

/-- **Pumping a word decomposition.**
For words $x, y, z$ over an alphabet and a natural number $i$, the pumped word is $x y^i z$: the
word $x$, followed by $i$ copies of $y$, followed by $z$. For $i = 0$ it is $xz$. -/
def pump (x y z : List Symbol) (i : ℕ) : List Symbol :=
  x ++ (List.replicate i y).flatten ++ z

@[simp]
theorem pump_zero (x y z : List Symbol) : pump x y z 0 = x ++ z := by
  simp [pump]

@[simp]
theorem pump_one (x y z : List Symbol) : pump x y z 1 = x ++ y ++ z := by
  simp [pump]

theorem pump_succ (x y z : List Symbol) (i : ℕ) :
    pump x y z (i + 1) = x ++ y ++ (List.replicate i y).flatten ++ z := by
  simp [pump, List.replicate_succ, List.append_assoc]

/-- **Pumping lengths of a language.**
Words are finite lists over an alphabet, and a language is a set of words. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ of length at least $n$ can be written as
$w = xyz$ with $|x| + |y| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$,
where $y^i$ is $y$ repeated $i$ times. In particular the nonempty middle part $y$ lies within the
first $n$ letters of $w$. -/
def IsPumpingLength (l : Language Symbol) (n : ℕ) : Prop :=
  ∀ w ∈ l, n ≤ w.length →
    ∃ x y z,
      w = x ++ y ++ z ∧
      x.length + y.length ≤ n ∧
      y ≠ [] ∧
      ∀ i, pump x y z i ∈ l

/-- **A larger number is again a pumping length.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. If $n$ is a
pumping length for $L$ and $n \le m$, then $m$ is a pumping length for $L$. -/
theorem IsPumpingLength.mono {l : Language Symbol} {n m : ℕ}
    (hn : IsPumpingLength l n) (hnm : n ≤ m) : IsPumpingLength l m := by
  intro w hw hlen
  obtain ⟨x, y, z, hxyz, hprefix, hy, hpump⟩ := hn w hw (hnm.trans hlen)
  exact ⟨x, y, z, hxyz, hprefix.trans hnm, hy, hpump⟩

/-- The property of being a pumping length is upward closed. -/
theorem isPumpingLength_iff_forall_ge {l : Language Symbol} {n : ℕ} :
    IsPumpingLength l n ↔ ∀ m ≥ n, IsPumpingLength l m := by
  constructor
  · exact fun hn m hnm ↦ hn.mono hnm
  · exact fun h ↦ h n le_rfl

/-- **A strict bound on all word lengths is a pumping length.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. If every
word of $L$ has length less than $n$, then $n$ is a pumping length for $L$, vacuously. -/
theorem IsPumpingLength.of_forall_length_lt {l : Language Symbol} {n : ℕ}
    (h : ∀ w ∈ l, w.length < n) : IsPumpingLength l n := by
  intro w hw hlen
  exfalso
  exact (Nat.not_succ_le_self w.length) ((h w hw).trans_le hlen)

/-- **Zero is a pumping length only for the empty language.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. For every
language $L$, $0$ is a pumping length for $L$ if and only if $L$ is empty: the condition $|xy| \le
0$ forces $y$ to be empty, so no word can be decomposed. -/
theorem isPumpingLength_zero_iff {l : Language Symbol} :
    IsPumpingLength l 0 ↔ l = 0 := by
  constructor
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨x, y, z, _, hprefix, hy, _⟩ := h w hw (Nat.zero_le _)
    have : y.length = 0 := by omega
    exact hy (List.length_eq_zero_iff.mp this)
  · rintro rfl
    exact IsPumpingLength.of_forall_length_lt (by simp)

/-- **Pumped words lie in a language containing x y* z.**
Words are finite lists over an alphabet, and a language is a set of words. If a language $L$
contains every word of the form $x y^k z$, that is, the concatenation of the single word $x$, any
number $k \ge 0$ of copies of $y$, and the single word $z$, then $x y^i z \in L$ for every $i \ge
0$. -/
theorem mem_of_pumping_language_le {l : Language Symbol} {x y z : List Symbol}
    (h : {x} * ({y} : Language Symbol)∗ * {z} ≤ l) (i : ℕ) : pump x y z i ∈ l := by
  apply h
  apply Language.append_mem_mul
  · apply Language.append_mem_mul (Set.mem_singleton _)
    apply Language.join_mem_kstar
    intro v hv
    exact Set.mem_singleton_iff.mpr (List.eq_of_mem_replicate hv)
  · exact Set.mem_singleton _

/-- Every regular language has a pumping length. -/
theorem IsRegular.exists_isPumpingLength {l : Language Symbol} (hl : l.IsRegular) :
    ∃ n, IsPumpingLength l n := by
  rcases hl with ⟨State, hState, M, rfl⟩
  let _ : Fintype State := hState
  refine ⟨Fintype.card State, ?_⟩
  intro w hw hlen
  obtain ⟨x, y, z, hxyz, hprefix, hy, hpump⟩ := M.pumping_lemma hw hlen
  exact ⟨x, y, z, hxyz, hprefix, hy, fun i ↦ mem_of_pumping_language_le hpump i⟩

/-- **Least pumping length of a regular language.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. Since every
regular language has a pumping length, the least pumping length of a regular language $L$ is the
smallest natural number that is a pumping length for $L$. -/
noncomputable def IsRegular.pumpingLength {l : Language Symbol} (hl : l.IsRegular) : ℕ :=
  by
    classical
    exact Nat.find (IsRegular.exists_isPumpingLength hl)

/-- **The least pumping length is a pumping length.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. For every
regular language $L$, its least pumping length, the smallest natural number that is a pumping length
for $L$, is itself a pumping length for $L$. -/
theorem IsRegular.pumpingLength_spec {l : Language Symbol} (hl : l.IsRegular) :
    IsPumpingLength l (IsRegular.pumpingLength hl) := by
  classical
  exact Nat.find_spec (IsRegular.exists_isPumpingLength hl)

/-- **Nothing below the least pumping length is a pumping length.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. The least
pumping length of a regular language is the smallest of its pumping lengths. For every regular
language $L$ and every $n$ smaller than its least pumping length, $n$ is not a pumping length for
$L$. -/
theorem IsRegular.not_isPumpingLength_of_lt {l : Language Symbol} (hl : l.IsRegular) {n : ℕ}
    (hn : n < IsRegular.pumpingLength hl) : ¬IsPumpingLength l n := by
  classical
  exact Nat.find_min (IsRegular.exists_isPumpingLength hl) hn

/-- **The least pumping length is zero exactly for the empty language.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. The least
pumping length of a regular language is the smallest of its pumping lengths. For every regular
language $L$, its least pumping length is $0$ if and only if $L$ is empty. -/
theorem IsRegular.pumpingLength_eq_zero_iff {l : Language Symbol} (hl : l.IsRegular) :
    IsRegular.pumpingLength hl = 0 ↔ l = 0 := by
  classical
  constructor
  · intro hzero
    apply isPumpingLength_zero_iff.mp
    simpa [hzero] using IsRegular.pumpingLength_spec hl
  · intro hlzero
    apply Nat.eq_zero_of_le_zero
    apply Nat.find_min'
    exact isPumpingLength_zero_iff.mpr hlzero

/-- **The pumping lemma for regular languages.**
Words are finite lists over an alphabet, and a language is regular when it is recognized by a
deterministic finite automaton. For every regular language $L$ there is a natural number $n$ such
that every word $w \in L$ with $|w| \ge n$ can be written as $w = xyz$ with $|x| + |y| \le n$ and
$y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$.

Equivalently, every regular language has a pumping length: a number $n$ with the property above. -/
theorem IsRegular.pumping {l : Language Symbol} (hl : l.IsRegular) :
    ∃ n, ∀ w ∈ l, n ≤ w.length →
      ∃ x y z,
        w = x ++ y ++ z ∧
        x.length + y.length ≤ n ∧
        y ≠ [] ∧
        ∀ i, pump x y z i ∈ l :=
  IsRegular.exists_isPumpingLength hl

/-- **The pumping criterion for non-regularity.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. Let $L$ be a
language such that for every $n$ there is a word $w \in L$ with $|w| \ge n$ such that every
decomposition $w = xyz$ with $|x| + |y| \le n$ and $y$ nonempty has some $i \ge 0$ with $x y^i z
\notin L$. Then $L$ is not regular. -/
theorem not_isRegular_of_pumping {l : Language Symbol}
    (h : ∀ n, ∃ w ∈ l, n ≤ w.length ∧
      ∀ x y z,
        w = x ++ y ++ z →
        x.length + y.length ≤ n →
        y ≠ [] →
        ∃ i, pump x y z i ∉ l) :
    ¬l.IsRegular := by
  intro hl
  obtain ⟨n, hn⟩ := IsRegular.exists_isPumpingLength hl
  obtain ⟨w, hw, hlen, hbad⟩ := h n
  obtain ⟨x, y, z, hxyz, hprefix, hy, hpump⟩ := hn w hw hlen
  obtain ⟨i, hi⟩ := hbad x y z hxyz hprefix hy
  exact hi (hpump i)

/-- **Non-regularity from one fixed pumping exponent per length.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. Let $L$ be a
language such that for every $n$ there are a word $w \in L$ with $|w| \ge n$ and an exponent $i \ge
0$ such that, for every decomposition $w = xyz$ with $|x| + |y| \le n$ and $y$ nonempty, the word $x
y^i z$ is not in $L$. Then $L$ is not regular. -/
theorem not_isRegular_of_fixed_pump {l : Language Symbol}
    (h : ∀ n, ∃ w ∈ l, n ≤ w.length ∧ ∃ i,
      ∀ x y z,
        w = x ++ y ++ z →
        x.length + y.length ≤ n →
        y ≠ [] →
        pump x y z i ∉ l) :
    ¬l.IsRegular := by
  apply not_isRegular_of_pumping
  intro n
  obtain ⟨w, hw, hlen, i, hi⟩ := h n
  exact ⟨w, hw, hlen, fun x y z hxyz hprefix hy ↦ ⟨i, hi x y z hxyz hprefix hy⟩⟩

/-- **Non-regularity by deleting the middle part.**
Words are finite lists over an alphabet, and a language is a set of words. A language is regular
when it is recognized by a deterministic finite automaton. For words $x, y, z$ and $i \ge 0$,
pumping gives the word $x y^i z$, in which $y$ is repeated $i$ times. A natural number $n$ is a
pumping length for a language $L$ when every word $w \in L$ with $|w| \ge n$ can be written as $w =
xyz$ with $|xy| \le n$ and $y$ nonempty, such that $x y^i z \in L$ for every $i \ge 0$. Let $L$ be a
language such that for every $n$ there is a word $w \in L$ with $|w| \ge n$ such that, for every
decomposition $w = xyz$ with $|x| + |y| \le n$ and $y$ nonempty, the word $xz$ is not in $L$. Then
$L$ is not regular. -/
theorem not_isRegular_of_pump_zero {l : Language Symbol}
    (h : ∀ n, ∃ w ∈ l, n ≤ w.length ∧
      ∀ x y z,
        w = x ++ y ++ z →
        x.length + y.length ≤ n →
        y ≠ [] →
        x ++ z ∉ l) :
    ¬l.IsRegular := by
  apply not_isRegular_of_fixed_pump
  intro n
  obtain ⟨w, hw, hlen, hdelete⟩ := h n
  refine ⟨w, hw, hlen, 0, ?_⟩
  intro x y z hxyz hprefix hy
  simpa using hdelete x y z hxyz hprefix hy

end Cslib.Language
