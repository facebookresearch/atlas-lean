/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.RecursiveVanEmdeBoas
import Mathlib.Tactic.Linarith

/-!
# Contiguous layout of fully allocated van Emde Boas trees

A record of depth `d`, over the universe of size $u_d = 2^{2^d}$ (`universeSize d`), is laid out
in consecutive machine words: a five-word header (presence, minimum, maximum, split size, child
span), then, for depth `d + 1`, the summary record and the $u_d$ cluster records of depth `d`,
one after another, all allocated whether empty or not. This file defines the word offsets of
this layout and proves that every child record lies inside its parent, after the header, that
distinct children do not overlap, that the header fields of a record and of all records nested
in it fill the record's words exactly once each, and that a depth-`d` record occupies between
$u_d$ and $8 u_d$ words, so $\Theta(u)$ words over a universe of size $u$.

The layout is index arithmetic only: it does not refer to the tree type of
`RecursiveVanEmdeBoas`, only to its universe sizes.

## References

* [E. D. Demaine, *Lecture 4: Divide and Conquer: van Emde Boas Trees*
  (pp. 3, 4 and 6)][demaine2015lecture4veb]
* [K. Schwarz, *van Emde Boas Trees* (slides 7, 76 and 98–112)][schwarz2016cs166veb]
  (not read; unverified)
* [P. van Emde Boas, R. Kaas and E. Zijlstra, *Design and implementation of an efficient
  priority queue*][vanemdeboas1976design] (not read; unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.RecursiveVanEmdeBoas.Layout

/-- **Header fields of a van Emde Boas record.** The header of every record, at every depth,
holds five words: a presence flag (whether the record represents any key), the minimum, the
maximum, the split size (the universe size of the children) and the child span (the number of
words of one child record). This field list is this layout's convention. -/
inductive HeaderField where
  /-- Whether the record represents any key. -/
  | present
  /-- The cached minimum. -/
  | minimum
  /-- The cached maximum. -/
  | maximum
  /-- The universe size of the child records. -/
  | splitSize
  /-- The number of words of one child record. -/
  | childSpan
  deriving DecidableEq

/-- **Header size.** Every record starts with a header of five words. -/
def headerWords : ℕ := 5

/-- **Word offset of a header field.** Inside a record, the presence flag, minimum, maximum,
split size and child span sit at word offsets $0, 1, 2, 3, 4$. -/
def HeaderField.offset : HeaderField → ℕ
  | .present => 0
  | .minimum => 1
  | .maximum => 2
  | .splitSize => 3
  | .childSpan => 4

/-- **Words of a fully allocated record.** A depth-zero record is its five-word header. A record
of depth `d + 1` is its header followed by the summary record and the $u_d$ cluster records, each
of depth `d`, so $\mathrm{span}(0) = 5$ and
$\mathrm{span}(d + 1) = 5 + (1 + u_d)\,\mathrm{span}(d)$, where $u_d = 2^{2^d}$. -/
def span : ℕ → ℕ
  | 0 => headerWords
  | d + 1 => headerWords + (1 + universeSize d) * span d

/-- **Word offset of a child record.** In a record of depth `d + 1`, a child is either the
summary (`none`) or the cluster number `i` (`some i`, with $0 \le i < u_d$). The summary starts
right after the header, at offset $5$, and cluster `i` starts at offset
$5 + (i + 1)\,\mathrm{span}(d)$, both relative to the first word of the parent; each child
occupies the $\mathrm{span}(d)$ words from its offset on. -/
def childOffset (d : ℕ) : Option (Fin (universeSize d)) → ℕ
  | none => headerWords
  | some i => headerWords + (i.val + 1) * span d

/-- **Word positions below a record.** A position below a record of depth `d` is either one of
the record's own header fields (`header f`), or, for a record of depth `d + 1`, a child (the
summary `none` or cluster `some i`) together with a position below that child, a record of
depth `d` (`child c p`). Following children down to a header field, the positions below a
record are the header fields of the record itself and of every record nested in it, in the
fully allocated tree. -/
inductive Position : ℕ → Type where
  /-- A header field of the record itself. -/
  | header {d : ℕ} (f : HeaderField) : Position d
  /-- A position below the child `c` of a record of depth `d + 1`. -/
  | child {d : ℕ} (c : Option (Fin (universeSize d))) (p : Position d) : Position (d + 1)

/-- **Word address of a position.** The address is relative to the first word of the record:
a header field sits at its offset, and a position below a child sits at the child's offset plus
its address relative to the first word of the child. -/
def Position.address : {d : ℕ} → Position d → ℕ
  | _, .header f => f.offset
  | _, .child (d := d) c p => childOffset d c + p.address

/-- **Contiguous layout of a fully allocated van Emde Boas tree.** Lay out a record of depth `d`,
over a universe of size $u_d = 2^{2^d}$, as a five-word header (presence, minimum, maximum, split
size, child span) followed, for a record of depth `d + 1`, by the summary record and the $u_d$
cluster records of depth `d`, all allocated whether empty or not, each occupying
$\mathrm{span}(d)$ words, where $\mathrm{span}(0) = 5$ and
$\mathrm{span}(d + 1) = 5 + (1 + u_d)\,\mathrm{span}(d)$; the summary starts at word offset $5$
of its parent and cluster $i$ at word offset $5 + (i + 1)\,\mathrm{span}(d)$. Then, for every
depth `d`:

* the five header fields sit at distinct word offsets below $5$;
* in a record of depth `d + 1`, every child record (the summary or any of the $u_d$ clusters)
  lies after the header and inside the parent: its words $[o, o + \mathrm{span}(d))$, where $o$
  is its offset, satisfy $5 \le o$ and $o + \mathrm{span}(d) \le \mathrm{span}(d + 1)$;
* any two distinct children of a record of depth `d + 1` occupy disjoint word ranges;
* a record of depth `d` occupies $\mathrm{span}(d)$ words with
  $u_d \le \mathrm{span}(d) \le 8\,u_d$, so the whole fully allocated tree over a universe of
  size $u$ fills $\Theta(u)$ contiguous words;
* the header fields of the record and of all records nested in it fill the record's words
  exactly: the address of every position below a record of depth `d` (a header field of the
  record itself, or a header field reached through a chain of children, with the address
  adding up the child offsets on the way) is below $\mathrm{span}(d)$, and every word
  $n < \mathrm{span}(d)$ is the address of exactly one such position.

The depth-zero case is included: a depth-zero record is its header alone, $\mathrm{span}(0) = 5$,
between $u_0 = 2$ and $8 u_0 = 16$. The five header fields and the order of the children are
this layout's conventions, and the bounds and the exact covering are derived here.

Source: [E. D. Demaine, *Lecture 4: Divide and Conquer: van Emde Boas Trees*
(p. 3: a summary and $\sqrt u$ clusters, each a structure of size $\sqrt u$; p. 4: the cached
minimum and maximum; p. 6: the $\Theta(u)$ space of the structure with every cluster
allocated)][demaine2015lecture4veb]. [K. Schwarz, *van Emde Boas Trees* (slides 7, 76 and
98–112; slides 111–112 for the space recurrence
$S(u) = (u^{1/2} + 1) S(u^{1/2}) + \Theta(u^{1/2}) = \Theta(u)$ of the fully allocated
structure)][schwarz2016cs166veb] (not read; unverified). [P. van Emde Boas, R. Kaas and
E. Zijlstra, *Design and implementation of an efficient priority
queue*][vanemdeboas1976design], for the van Emde Boas structure (not read; unverified). -/
theorem contiguous_layout (d : ℕ) :
    (∀ f : HeaderField, f.offset < headerWords) ∧ Function.Injective HeaderField.offset ∧
    (∀ c : Option (Fin (universeSize d)),
      headerWords ≤ childOffset d c ∧ childOffset d c + span d ≤ span (d + 1)) ∧
    (∀ c c' : Option (Fin (universeSize d)), c ≠ c' →
      childOffset d c + span d ≤ childOffset d c' ∨
        childOffset d c' + span d ≤ childOffset d c) ∧
    universeSize d ≤ span d ∧ span d ≤ 8 * universeSize d ∧
    (∀ p : Position d, p.address < span d) ∧
    (∀ n, n < span d → ∃! p : Position d, p.address = n) := by
  have two_le : ∀ e, 2 ≤ universeSize e := by
    intro e
    induction e with
    | zero => exact le_rfl
    | succ e ih =>
      change 2 ≤ universeSize e * universeSize e
      nlinarith
  have lower : ∀ e, universeSize e ≤ span e := by
    intro e
    induction e with
    | zero => decide
    | succ e ih =>
      change universeSize e * universeSize e ≤ headerWords + (1 + universeSize e) * span e
      have := Nat.mul_le_mul_left (universeSize e) ih
      nlinarith
  have upper : ∀ e, span e + 11 ≤ 8 * universeSize e := by
    intro e
    induction e with
    | zero => decide
    | succ e ih =>
      change headerWords + (1 + universeSize e) * span e + 11 ≤
        8 * (universeSize e * universeSize e)
      have h2 := two_le e
      have := Nat.mul_le_mul_left (1 + universeSize e) ih
      simp only [headerWords]
      nlinarith
  have hdr : ∀ f : HeaderField, f.offset < headerWords := by
    intro f
    cases f <;> decide
  have hdrInj : Function.Injective HeaderField.offset := by
    intro f g h
    cases f <;> cases g <;> first | rfl | (simp [HeaderField.offset] at h)
  have hdrOnto : ∀ n, n < headerWords → ∃ f : HeaderField, f.offset = n := by
    intro n hn
    rcases n with _ | _ | _ | _ | _ | n
    · exact ⟨.present, rfl⟩
    · exact ⟨.minimum, rfl⟩
    · exact ⟨.maximum, rfl⟩
    · exact ⟨.splitSize, rfl⟩
    · exact ⟨.childSpan, rfl⟩
    · simp only [headerWords] at hn
      omega
  have five_le : ∀ e, headerWords ≤ span e := by
    intro e
    cases e with
    | zero => exact le_rfl
    | succ e => exact Nat.le_add_right _ _
  have inside : ∀ e (c : Option (Fin (universeSize e))),
      headerWords ≤ childOffset e c ∧ childOffset e c + span e ≤ span (e + 1) := by
    intro e c
    cases c with
    | none =>
      refine ⟨le_rfl, ?_⟩
      change headerWords + span e ≤ headerWords + (1 + universeSize e) * span e
      have := two_le e
      nlinarith
    | some i =>
      refine ⟨Nat.le_add_right _ _, ?_⟩
      change headerWords + (i.val + 1) * span e + span e ≤
        headerWords + (1 + universeSize e) * span e
      have hi : i.val + 2 ≤ 1 + universeSize e := by have := i.isLt; omega
      have := Nat.mul_le_mul_right (span e) hi
      nlinarith
  have disjoint : ∀ e (c c' : Option (Fin (universeSize e))), c ≠ c' →
      childOffset e c + span e ≤ childOffset e c' ∨
        childOffset e c' + span e ≤ childOffset e c := by
    intro e c c' hne
    cases c with
    | none =>
      cases c' with
      | none => exact absurd rfl hne
      | some j =>
        left
        change headerWords + span e ≤ headerWords + (j.val + 1) * span e
        nlinarith
    | some i =>
      cases c' with
      | none =>
        right
        change headerWords + span e ≤ headerWords + (i.val + 1) * span e
        nlinarith
      | some j =>
        have hij : i.val ≠ j.val := fun h => hne (congrArg some (Fin.ext h))
        change headerWords + (i.val + 1) * span e + span e ≤ headerWords + (j.val + 1) * span e ∨
          headerWords + (j.val + 1) * span e + span e ≤ headerWords + (i.val + 1) * span e
        rcases Nat.lt_or_gt_of_ne hij with h | h
        · left
          have := Nat.mul_le_mul_right (span e) (show i.val + 2 ≤ j.val + 1 by omega)
          nlinarith
        · right
          have := Nat.mul_le_mul_right (span e) (show j.val + 2 ≤ i.val + 1 by omega)
          nlinarith
  have layout : ∀ e, (∀ p : Position e, p.address < span e) ∧
      (∀ p q : Position e, p.address = q.address → p = q) ∧
      (∀ n, n < span e → ∃ p : Position e, p.address = n) := by
    intro e
    induction e with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro p
        cases p with
        | header f => exact hdr f
      · intro p q h
        cases p with
        | header f =>
          cases q with
          | header g => exact congrArg _ (hdrInj h)
      · intro n hn
        obtain ⟨f, hf⟩ := hdrOnto n hn
        exact ⟨.header f, hf⟩
    | succ e ih =>
      obtain ⟨ihlt, ihinj, ihonto⟩ := ih
      refine ⟨?_, ?_, ?_⟩
      · intro p
        cases p with
        | header f => exact lt_of_lt_of_le (hdr f) (five_le _)
        | child c p =>
          simp only [Position.address]
          have := ihlt p
          have := (inside e c).2
          omega
      · intro p q h
        cases p with
        | header f =>
          cases q with
          | header g => exact congrArg _ (hdrInj h)
          | child c q =>
            simp only [Position.address] at h
            have := hdr f
            have := (inside e c).1
            omega
        | child c p =>
          cases q with
          | header g =>
            simp only [Position.address] at h
            have := hdr g
            have := (inside e c).1
            omega
          | child c' q =>
            simp only [Position.address] at h
            by_cases hc : c = c'
            · subst hc
              have hpq := ihinj p q (by omega)
              subst hpq
              rfl
            · exfalso
              have := ihlt p
              have := ihlt q
              rcases disjoint e c c' hc with h' | h' <;> omega
      · intro n hn
        by_cases h5 : n < headerWords
        · obtain ⟨f, hf⟩ := hdrOnto n h5
          exact ⟨.header f, hf⟩
        · have hs : 0 < span e := lt_of_lt_of_le (by decide) (five_le e)
          obtain ⟨m, rfl⟩ : ∃ m, n = headerWords + m := ⟨n - headerWords, by omega⟩
          have hmlt : m < (1 + universeSize e) * span e := by
            have : headerWords + m < headerWords + (1 + universeSize e) * span e := hn
            omega
          have hj : m / span e < 1 + universeSize e := (Nat.div_lt_iff_lt_mul hs).2 hmlt
          obtain ⟨p, hp⟩ := ihonto (m % span e) (Nat.mod_lt _ hs)
          have hdm := Nat.div_add_mod m (span e)
          generalize m / span e = q at hj hdm
          by_cases hq0 : q = 0
          · refine ⟨.child none p, ?_⟩
            simp only [Position.address, childOffset]
            rw [hq0, Nat.mul_zero, Nat.zero_add] at hdm
            omega
          · refine ⟨.child (some ⟨q - 1, by omega⟩) p, ?_⟩
            simp only [Position.address, childOffset]
            rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq0), Nat.mul_comm, hp,
              Nat.add_assoc, hdm]
  refine ⟨hdr, hdrInj, inside d, disjoint d, lower d, by have := upper d; omega,
    (layout d).1, ?_⟩
  intro n hn
  obtain ⟨p, hp⟩ := (layout d).2.2 n hn
  exact ⟨p, hp, fun q hq => (layout d).2.1 q p (hq.trans hp.symm)⟩

end Cslib.Algorithms.Lean.RecursiveVanEmdeBoas.Layout
