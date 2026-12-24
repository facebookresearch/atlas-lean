/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.SequenceAlignment
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.ReduceOption
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Option.NAry
import Mathlib.Tactic.Abel

/-!
# Frameshift-aware score of a coding sequence alignment

Jammali, Kuitche, Rachati, Bélanger, Scott and Ouangraoua define a score of an alignment of two
coding DNA sequences (CDS: words whose length is a multiple of $3$, read as codons) that works at
the level of amino acids and charges a frameshift both for its opening and for every codon
translated in a shifted frame ([S. Jammali, E. Kuitche, A. Rachati, F. Bélanger, M. Scott and
A. Ouangraoua, *Aligning coding sequences with frameshift extension penalties* (Preliminaries and
Definition 3)][jammali2017frameshift]). This file defines their score for an alignment given as a
list of columns (`Cslib.Algorithms.Lean.Alignment`).

## Main definitions

* `IsCDS`: the words whose length is a multiple of $3$.
* `IsGroupedCodonEnd`: column `k` holds the last nucleotide of a codon of a gapped row whose
  three nucleotides occupy the columns `k - 2`, `k - 1` and `k`.
* `imColumns`, `fsExtColumns`, `inDelColumns`, `fsInitColumns`: the classes IM, FSext, InDel and
  FSinit of the codons of one row with respect to the other, each codon identified by the column
  of its last nucleotide.
* `mfsColumns`: the columns of the nucleotides of FSinit codons that face a letter (MFS).
* `frameshiftScore`: the score of an alignment.

## Main statements

* `imColumns_comm`: $\mathrm{IM}_{X \to Y} = \mathrm{IM}_{Y \to X}$.

The other lemmas check the construction:

* `card_codonEnds_eq_add`: the number of codons of a row is the sum of the sizes of IM, FSext,
  InDel and FSinit.
* `card_codonEnds`: a row with $n$ letters has $\lfloor n/3 \rfloor$ codons.
* `fsOpen_coeff_eq_card_fsInitColumns`: for a row whose letters form a CDS, and scores in a
  division ring of characteristic zero, the coefficient of $\texttt{fs\_open}$ is the number of
  FSinit codons.
* `frameshiftScore_swap`: the score does not change when the two rows are swapped, if the
  amino-acid score $s_{aa}$ is symmetric.

The bodies of the definitions are not exposed to importers, which use the unfolding lemmas instead:
`isCDS_iff`, `letterRank_def`, `isCodonEnd_iff`, `codonAt_isSome_iff`, `codonAt_eq_some_iff`,
`isGroupedCodonEnd_iff`, the membership lemmas `mem_codonEnds`, `mem_imColumns`,
`mem_fsExtColumns`, `mem_inDelColumns`, `mem_fsInitColumns_iff` and `mem_mfsColumns`, and
`frameshiftScore_def`, which writes the score out in terms of the classes.

## Implementation notes

* A gapped row is a `List (Option α)`: `some a` is the letter `a` and `none` a gap. Columns are
  numbered from `0`, where Jammali et al. number them from `1`, and an entry past the end of a row
  reads as a gap (`List.getD r k none`).
* A codon of a row is identified by the column `k` of its last nucleotide: `k` holds a letter,
  and the letters in the columns `0, …, k` number a multiple of $3$ (`IsCodonEnd`, `codonEnds`).
  The letters of a row that come after its last complete codon belong to no codon.
* The amino-acid score of two codons is the score of their images under a translation map `tr`
  from codons to amino acids: synonymous codons score alike. The score of the codons in columns
  `k - 2`, `k - 1` and `k` of two rows is `0` when one of these six entries is a gap, and the
  score of two entries is `0` unless both are letters.
* The coefficient of `fs_open` is the one Jammali et al. write in their Definition 3, $|X|/3$
  minus the sizes of IM, FSext and InDel. Here it is computed in the division ring of the scores,
  with $x/0$ read as $0$: where $2 = 0$ in that ring the halves are $0$, and where $3 = 0$ the
  quotient $|X|/3$ is $0$.
* The definitions ask for no symmetry of the scores, no sign of the costs, no particular
  alphabet and no condition on the alignment; Jammali et al. work with symmetric scores, negative
  costs, the nucleotides $A, C, G, T$ and alignments of two CDS with no column of two gaps
  (Definitions 1–3).

## References

* [S. Jammali, E. Kuitche, A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua, *Aligning coding
  sequences with frameshift extension penalties*][jammali2017frameshift]
-/

public section

namespace Cslib.Bioinformatics.Alignment.FrameshiftScore

open Cslib.Algorithms.Lean

variable {α β K : Type*}

/-- **Coding sequence (CDS).** A word $s$ over an alphabet $\alpha$ is a coding sequence when its
length $|s|$ is a multiple of $3$.

Source: introduced here, for the coding DNA sequences of [S. Jammali, E. Kuitche, A. Rachati,
F. Bélanger, M. Scott and A. Ouangraoua, *Aligning coding sequences with frameshift extension
penalties* (Definition 1)][jammali2017frameshift]. Jammali et al. define a CDS as a word over the
nucleotides $A, C, G, T$ whose length is a multiple of $3$, and read it as $|s|/3$ codons. -/
def IsCDS (s : List α) : Prop := 3 ∣ s.length

instance instDecidableIsCDS (s : List α) : Decidable (IsCDS s) :=
  inferInstanceAs (Decidable (3 ∣ s.length))

-- The number of letters among the entries of the gapped row `r` in the columns `0, …, k`.
@[nolint docBlame]
def letterRank (r : List (Option α)) (k : ℕ) : ℕ := ((r.take (k + 1)).reduceOption).length

-- Column `k` of the gapped row `r` holds the last nucleotide of a codon: a letter, preceded in the
-- columns `0, …, k - 1` by a number of letters that makes their count a multiple of `3`.
@[nolint docBlame]
def IsCodonEnd (r : List (Option α)) (k : ℕ) : Prop :=
  (r.getD k none).isSome ∧ 3 ∣ letterRank r k

instance instDecidableIsCodonEnd (r : List (Option α)) (k : ℕ) : Decidable (IsCodonEnd r k) :=
  inferInstanceAs (Decidable ((r.getD k none).isSome ∧ 3 ∣ letterRank r k))

-- The letters of the gapped row `r` in the columns `k - 2`, `k - 1` and `k`, when `k ≥ 2` and
-- these three entries are letters.
@[nolint docBlame]
def codonAt (r : List (Option α)) (k : ℕ) : Option (α × α × α) :=
  if 2 ≤ k then
    match r.getD (k - 2) none, r.getD (k - 1) none, r.getD k none with
    | some a, some b, some c => some (a, b, c)
    | _, _, _ => none
  else none

/-- **Grouped codon of a gapped row (CDS alignment).** A gapped row $r$ is a finite list of
entries $r[0], r[1], \dots$ (in columns numbered from $0$), each a letter of an alphabet $\alpha$
or a gap; an entry past the end of the list reads as a gap. Column $k$ ends a grouped codon of $r$
when $k \ge 2$, the entries $r[k-2]$, $r[k-1]$ and $r[k]$ are letters, and the number of letters
among $r[0], \dots, r[k]$ is a multiple of $3$, say $3i$: the letters in these three consecutive
columns are the letters number $3i - 2$, $3i - 1$ and $3i$ of the word of the letters of $r$, read
in order, that is, its $i$-th codon.

Source: introduced here, for the grouped codons of [S. Jammali, E. Kuitche, A. Rachati,
F. Bélanger, M. Scott and A. Ouangraoua, *Aligning coding sequences with frameshift extension
penalties* (Preliminaries, after Definition 2)][jammali2017frameshift]. In an alignment with no
column of two gaps between two CDS, with columns numbered from $1$, Jammali et al. call a codon
grouped when its three nucleotides occupy three consecutive columns, and they identify each codon by
the column of its last nucleotide. -/
def IsGroupedCodonEnd (r : List (Option α)) (k : ℕ) : Prop :=
  IsCodonEnd r k ∧ (codonAt r k).isSome

instance instDecidableIsGroupedCodonEnd (r : List (Option α)) (k : ℕ) :
    Decidable (IsGroupedCodonEnd r k) :=
  inferInstanceAs (Decidable (IsCodonEnd r k ∧ (codonAt r k).isSome))

-- The columns of the gapped row `r` that hold the last nucleotide of a codon.
@[nolint docBlame]
def codonEnds (r : List (Option α)) : Finset ℕ := (Finset.range r.length).filter (IsCodonEnd r)

/-- **In-frame matching codons (IM) of a CDS alignment.** Let $X'$ and $Y'$ be gapped rows:
finite lists of entries, in columns numbered from $0$, each a letter of an alphabet $\alpha$ or a
gap (an entry past the end of a list reads as a gap); $X$ and $Y$ are the words of their letters,
read in order. Column $k$ ends a grouped codon of a row $r$
when $k \ge 2$, the entries $r[k-2]$, $r[k-1]$ and $r[k]$ are letters, and the number of letters
among $r[0], \dots, r[k]$ is a multiple of $3$. The set $\mathrm{IM}_{X \to Y}$ consists of the
columns $k$ that end a grouped codon of $X'$ and a grouped codon of $Y'$: a codon of $X$ in the
columns $k-2$, $k-1$, $k$ faces a codon of $Y$.

Source: introduced here, for the in-frame matching codons of [S. Jammali, E. Kuitche,
A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua, *Aligning coding sequences with frameshift
extension penalties* (Preliminaries, item 1 of the partition of the codons)][jammali2017frameshift].
For the two rows of an alignment with no column of two gaps between two CDS, with columns numbered
from $1$, Jammali et al. define them as the grouped codons that face a codon of the other CDS. -/
def imColumns (X Y : List (Option α)) : Finset ℕ :=
  (Finset.range X.length).filter fun k => IsGroupedCodonEnd X k ∧ IsGroupedCodonEnd Y k

/-- **Frameshift extension codons (FSext) of a CDS alignment.** Let $X'$ and $Y'$ be gapped rows:
finite lists of entries, in columns numbered from $0$, each a letter of an alphabet $\alpha$ or a
gap (an entry past the end of a list reads as a gap); $X$ and $Y$ are the words of their letters,
read in order. Column $k$ ends a grouped codon of $X'$ when
$k \ge 2$, the entries $X'[k-2]$, $X'[k-1]$ and $X'[k]$ are letters, and the number of letters
among $X'[0], \dots, X'[k]$ is a multiple of $3$. The set $\mathrm{FSext}_{X \to Y}$ consists of
the columns $k$ that end a grouped codon of $X'$ such that $Y'[k-2]$, $Y'[k-1]$ and $Y'[k]$ are
letters and the number of letters among $Y'[0], \dots, Y'[k]$ is not a multiple of $3$: the codon
of $X$ in these columns faces three consecutive letters of $Y$ that are not a codon of $Y$.

Source: introduced here, for the frameshift extension codons of [S. Jammali, E. Kuitche,
A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua, *Aligning coding sequences with frameshift
extension penalties* (Preliminaries, item 2 of the partition of the codons)][jammali2017frameshift].
For the two rows of an alignment with no column of two gaps between two CDS, Jammali et al. define
them as the grouped codons that face three consecutive nucleotides straddling two codons of the
other CDS. -/
def fsExtColumns (X Y : List (Option α)) : Finset ℕ :=
  (Finset.range X.length).filter fun k =>
    IsGroupedCodonEnd X k ∧ (codonAt Y k).isSome ∧ ¬IsCodonEnd Y k

/-- **Deleted or inserted codons (InDel) of a CDS alignment.** Let $X'$ and $Y'$ be gapped rows:
finite lists of entries, in columns numbered from $0$, each a letter of an alphabet $\alpha$ or a
gap (an entry past the end of a list reads as a gap). Column $k$ ends a grouped codon of $X'$ when
$k \ge 2$, the entries $X'[k-2]$, $X'[k-1]$ and $X'[k]$ are letters, and the number of letters
among $X'[0], \dots, X'[k]$ is a multiple of $3$. The set $\mathrm{InDel}_{X \to Y}$ consists of
the columns $k$ that end a grouped codon of $X'$ such that $Y'[k-2]$, $Y'[k-1]$ and $Y'[k]$ are
gaps.

Source: introduced here, for the deleted or inserted codons of [S. Jammali, E. Kuitche,
A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua, *Aligning coding sequences with frameshift
extension penalties* (Preliminaries, item 3 of the partition of the codons)][jammali2017frameshift].
For the two rows of an alignment with no column of two gaps between two CDS, Jammali et al. define
them as the grouped codons that face three gaps. -/
def inDelColumns (X Y : List (Option α)) : Finset ℕ :=
  (Finset.range X.length).filter fun k =>
    IsGroupedCodonEnd X k ∧ (Y.getD (k - 2) none).isNone ∧ (Y.getD (k - 1) none).isNone ∧
      (Y.getD k none).isNone

/-- **Frameshift initiation codons (FSinit) of a CDS alignment.** Let $X'$ and $Y'$ be gapped
rows: finite lists of entries, in columns numbered from $0$, each a letter of an alphabet $\alpha$
or a gap (an entry past the end of a list reads as a gap). Column $k$ ends a codon of $X'$ when
$X'[k]$ is a letter and the number of letters among $X'[0], \dots, X'[k]$ is a multiple of $3$
(the codon is then grouped if moreover $k \ge 2$ and $X'[k-2]$, $X'[k-1]$ are letters). The set
$\mathrm{FSinit}_{X \to Y}$ consists of the columns that end a codon of $X'$ and lie in none of
$\mathrm{IM}_{X \to Y}$, $\mathrm{FSext}_{X \to Y}$ and $\mathrm{InDel}_{X \to Y}$, that is, of
the columns $k$ ending a codon of $X'$ that is not grouped, or that is grouped while
$Y'[k-2]$, $Y'[k-1]$, $Y'[k]$ are neither three letters nor three gaps.

Source: introduced here, for the frameshift initiation codons of [S. Jammali, E. Kuitche,
A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua, *Aligning coding sequences with frameshift
extension penalties* (Preliminaries, item 4 of the partition of the codons)][jammali2017frameshift].
For the two rows of an alignment with no column of two gaps between two CDS, Jammali et al. define
them as the codons in none of the three other classes. -/
def fsInitColumns (X Y : List (Option α)) : Finset ℕ :=
  codonEnds X \ (imColumns X Y ∪ fsExtColumns X Y ∪ inDelColumns X Y)

/-- **Matching nucleotides in FSinit codons (MFS) of a CDS alignment.** Let $X'$ and $Y'$ be
gapped rows: finite lists of entries, in columns numbered from $0$, each a letter of an alphabet
$\alpha$ or a gap (an entry past the end of a list reads as a gap), and let $\rho(j)$ be the number
of letters among $X'[0], \dots, X'[j]$: a letter $X'[j]$ is the letter number $\rho(j)$ of the
word of the letters of $X'$, whose letters number $3i-2$, $3i-1$ and $3i$ form its $i$-th codon.
Column $k$ ends a codon of $X'$ when
$X'[k]$ is a letter and $\rho(k)$ is a multiple of $3$, and the codon is grouped if moreover
$k \ge 2$ and $X'[k-2]$, $X'[k-1]$ are letters. Let $\mathrm{FSinit}_{X \to Y}$ be the set of
columns $k$ ending a codon of $X'$ that is not grouped, or that is grouped while $Y'[k-2]$,
$Y'[k-1]$, $Y'[k]$ are neither three letters nor three gaps. The set $\mathrm{MFS}_{X \to Y}$
consists of the columns $j$ such that $X'[j]$ and $Y'[j]$ are letters and
$\lceil \rho(j)/3 \rceil = \lceil \rho(e)/3 \rceil$ for some $e \in \mathrm{FSinit}_{X \to Y}$:
the columns of the letters of $X'$ in FSinit codons that face a letter of $Y'$.

Source: introduced here, for the matching nucleotides in FSinit codons of [S. Jammali,
E. Kuitche, A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua, *Aligning coding sequences with
frameshift extension penalties* (Preliminaries, item 4 of the partition of the codons and the
notation after it)][jammali2017frameshift]. For the two rows of an alignment with no column of two
gaps between two CDS, Jammali et al. define them as the nucleotides of FSinit codons that face a
nucleotide of the other CDS, and identify each of them by its column. -/
def mfsColumns (X Y : List (Option α)) : Finset ℕ :=
  (Finset.range X.length).filter fun j =>
    (X.getD j none).isSome ∧ (Y.getD j none).isSome ∧
      ∃ e ∈ fsInitColumns X Y, (letterRank X e + 2) / 3 = (letterRank X j + 2) / 3

-- The amino-acid score `saa (tr x) (tr y)` of the codons `x` and `y` that two gapped rows hold in
-- the columns `k - 2`, `k - 1` and `k`, and `0` when one of these six entries is a gap.
private def codonPairScore [Zero K] (tr : α × α × α → β) (saa : β → β → K) (X Y : List (Option α))
    (k : ℕ) : K :=
  (Option.map₂ (fun x y => saa (tr x) (tr y)) (codonAt X k) (codonAt Y k)).getD 0

-- The part of the score that belongs to the direction from the row `X` to the row `Y`: the
-- bracket in the formula of Jammali et al. (Definition 3).
private def directionalScore [DivisionRing K] (tr : α × α × α → β) (saa : β → β → K)
    (san : α → α → K) (gap fsOpen fsExtend : K) (X Y : List (Option α)) : K :=
  ∑ k ∈ fsExtColumns X Y, (codonPairScore tr saa X Y k / 2 + fsExtend) +
    ((inDelColumns X Y).card : K) * gap +
    ((X.reduceOption.length : K) / 3 - (imColumns X Y).card - (fsExtColumns X Y).card -
      (inDelColumns X Y).card) * fsOpen +
    ∑ k ∈ mfsColumns X Y, (Option.map₂ san (X.getD k none) (Y.getD k none)).getD 0 / 2

/-- **Frameshift-aware CDS alignment score.** Let $\alpha$ be an alphabet,
$\mathrm{tr}$ a map from codons (triples of letters) to amino acids (elements of a type $\beta$),
$s_{aa}$ a score on pairs of amino acids and $s_{an}$ a score on pairs of letters, with values in
a division ring $K$, and $\texttt{gap}, \texttt{fs\_open}, \texttt{fs\_extend} \in K$. An
alignment is a finite list of columns, each a pair of entries that are letters of $\alpha$ or
gaps. Its rows $A'$ and $B'$ are the lists of first and of second entries, with columns numbered
from $0$, and $A$ and $B$ are the words of the letters of $A'$ and of $B'$, read in order.

For a row $X'$, with $X$ the word of its letters, and a column $k$, let $\rho_{X'}(k)$ be the
number of letters among $X'[0], \dots, X'[k]$. Column $k$ ends a codon of $X'$ when $X'[k]$ is a
letter and $\rho_{X'}(k)$ is a multiple of $3$: the codons of $X$ are its factors
$X_{3i-2} X_{3i-1} X_{3i}$ with $3i \le |X|$ (letters numbered from $1$), each identified by the
column of its last letter. The codon is grouped if moreover $k \ge 2$ and $X'[k-2]$, $X'[k-1]$ are
letters. For $(X, Y) = (A, B)$ and for $(X, Y) = (B, A)$:

* $\mathrm{IM}_{X \to Y}$ is the set of columns that end a grouped codon of $X'$ and a grouped
  codon of $Y'$;
* $\mathrm{FSext}_{X \to Y}$ is the set of columns $k$ that end a grouped codon of $X'$ such
  that $Y'[k-2]$, $Y'[k-1]$, $Y'[k]$ are letters and $\rho_{Y'}(k)$ is not a multiple of $3$;
* $\mathrm{InDel}_{X \to Y}$ is the set of columns $k$ that end a grouped codon of $X'$ such
  that $Y'[k-2]$, $Y'[k-1]$, $Y'[k]$ are gaps;
* $\mathrm{FSinit}_{X \to Y}$ is the set of columns that end a codon of $X'$ and lie in none of
  the three sets above;
* $\mathrm{MFS}_{X \to Y}$ is the set of columns $j$ such that $X'[j]$ and $Y'[j]$ are letters
  and $\lceil \rho_{X'}(j)/3 \rceil = \lceil \rho_{X'}(e)/3 \rceil$ for some
  $e \in \mathrm{FSinit}_{X \to Y}$, that is, $X'[j]$ belongs to an FSinit codon.

Write $s_{aa}(X'[k-2..k], Y'[k-2..k])$ for $s_{aa}(\mathrm{tr}(x), \mathrm{tr}(y))$ when $X'$
and $Y'$ hold letters in the columns $k-2$, $k-1$ and $k$, forming the codons $x$ and $y$, and for
$0$ otherwise; write $s_{an}(X'[k], Y'[k])$ for the score of these two entries when both are
letters, and for $0$ otherwise. The score of the alignment is

$$
\begin{aligned}
\mathrm{score}(A', B') = {} & \sum_{k \in \mathrm{IM}_{A \to B}}
  s_{aa}\big(A'[k-2..k], B'[k-2..k]\big) \\
& + \sum_{(X, Y)} \Big[ \sum_{k \in \mathrm{FSext}_{X \to Y}} \Big( \tfrac12\,
  s_{aa}\big(X'[k-2..k], Y'[k-2..k]\big) + \texttt{fs\_extend} \Big) \\
& \qquad + |\mathrm{InDel}_{X \to Y}|\,\texttt{gap} \\
& \qquad + \Big( \tfrac{|X|}{3} - |\mathrm{IM}_{X \to Y}| - |\mathrm{FSext}_{X \to Y}| \\
& \qquad\qquad - |\mathrm{InDel}_{X \to Y}| \Big) \texttt{fs\_open} \\
& \qquad + \sum_{k \in \mathrm{MFS}_{X \to Y}} \tfrac12\, s_{an}\big(X'[k], Y'[k]\big) \Big],
\end{aligned}
$$

where the outer sum runs over $(X, Y) = (A, B)$ and $(X, Y) = (B, A)$, $|X|$ is the length of
$X$, $|S|$ is the number of elements of a set $S$, and the divisions are those of $K$, with $x/0$
read as $0$: where $2 = 0$ in $K$ the halves are $0$, and where $3 = 0$ the quotient $|X|/3$ is
$0$.

Source: introduced here, for the score of an alignment of two CDS of [S. Jammali, E. Kuitche,
A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua, *Aligning coding sequences with frameshift
extension penalties* (Definition 3, with the partition of the codons and the notation of the
Preliminaries)][jammali2017frameshift]. Jammali et al. define it for alignments with no column of
two gaps between two CDS over the nucleotides $A, C, G, T$, with a symmetric amino-acid score
$s_{aa}$ that gives codons with silent mutations the score of identity, a symmetric nucleotide
score $s_{an}$ and negative costs $\texttt{gap}$, $\texttt{fs\_open}$ and $\texttt{fs\_extend}$. -/
def frameshiftScore [DivisionRing K] (tr : α × α × α → β) (saa : β → β → K) (san : α → α → K)
    (gap fsOpen fsExtend : K) (aln : Alignment α) : K :=
  ∑ k ∈ imColumns (aln.map Prod.fst) (aln.map Prod.snd),
      codonPairScore tr saa (aln.map Prod.fst) (aln.map Prod.snd) k +
    directionalScore tr saa san gap fsOpen fsExtend (aln.map Prod.fst) (aln.map Prod.snd) +
    directionalScore tr saa san gap fsOpen fsExtend (aln.map Prod.snd) (aln.map Prod.fst)


/-! ### Unfolding lemmas -/

private theorem lt_length_of_isSome {r : List (Option α)} {k : ℕ} (h : (r.getD k none).isSome) :
    k < r.length := by
  by_contra hk
  rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)] at h
  simp at h

-- `IsCDS` unfolded: the length of the word is a multiple of `3`.
theorem isCDS_iff (s : List α) : IsCDS s ↔ 3 ∣ s.length := Iff.rfl

-- `letterRank` unfolded: the number of letters among the first `k + 1` entries of the row.
theorem letterRank_def (r : List (Option α)) (k : ℕ) :
    letterRank r k = ((r.take (k + 1)).reduceOption).length := by
  simp only [letterRank]

-- `IsCodonEnd` unfolded: a letter in column `k`, and a multiple of `3` letters up to it.
theorem isCodonEnd_iff {r : List (Option α)} {k : ℕ} :
    IsCodonEnd r k ↔ (r.getD k none).isSome ∧ 3 ∣ letterRank r k := Iff.rfl

theorem codonAt_isSome_iff {r : List (Option α)} {k : ℕ} :
    (codonAt r k).isSome ↔ 2 ≤ k ∧ (r.getD (k - 2) none).isSome ∧
      (r.getD (k - 1) none).isSome ∧ (r.getD k none).isSome := by
  unfold codonAt
  split_ifs with hk
  · rcases r.getD (k - 2) none with _ | a <;> rcases r.getD (k - 1) none with _ | b <;>
      rcases r.getD k none with _ | c <;> simp [hk]
  · simp [hk]

-- The value of `codonAt`: the three letters in the columns `k - 2`, `k - 1` and `k`.
theorem codonAt_eq_some_iff {r : List (Option α)} {k : ℕ} {a b c : α} :
    codonAt r k = some (a, b, c) ↔ 2 ≤ k ∧ r.getD (k - 2) none = some a ∧
      r.getD (k - 1) none = some b ∧ r.getD k none = some c := by
  unfold codonAt
  split_ifs with hk
  · rcases r.getD (k - 2) none with _ | a' <;> rcases r.getD (k - 1) none with _ | b' <;>
      rcases r.getD k none with _ | c' <;> simp [hk]
  · simp [hk]

-- `IsGroupedCodonEnd` unfolded: `k ≥ 2`, letters in the two columns before `k`, a codon end.
theorem isGroupedCodonEnd_iff {r : List (Option α)} {k : ℕ} :
    IsGroupedCodonEnd r k ↔ 2 ≤ k ∧ (r.getD (k - 2) none).isSome ∧
      (r.getD (k - 1) none).isSome ∧ IsCodonEnd r k := by
  unfold IsGroupedCodonEnd
  rw [codonAt_isSome_iff]
  constructor
  · rintro ⟨hE, h2, hA, hB, -⟩
    exact ⟨h2, hA, hB, hE⟩
  · rintro ⟨h2, hA, hB, hE⟩
    exact ⟨hE, h2, hA, hB, hE.1⟩

-- Membership in `codonEnds`: the columns that end a codon of the row.
@[simp]
theorem mem_codonEnds {r : List (Option α)} {k : ℕ} : k ∈ codonEnds r ↔ IsCodonEnd r k := by
  simp only [codonEnds, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨lt_length_of_isSome h.1, h⟩⟩

-- Membership in IM (`imColumns`).
@[simp]
theorem mem_imColumns {X Y : List (Option α)} {k : ℕ} :
    k ∈ imColumns X Y ↔ IsGroupedCodonEnd X k ∧ IsGroupedCodonEnd Y k := by
  simp only [imColumns, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨lt_length_of_isSome h.1.1.1, h⟩⟩

-- Membership in FSext (`fsExtColumns`).
@[simp]
theorem mem_fsExtColumns {X Y : List (Option α)} {k : ℕ} :
    k ∈ fsExtColumns X Y ↔
      IsGroupedCodonEnd X k ∧ (codonAt Y k).isSome ∧ ¬IsCodonEnd Y k := by
  simp only [fsExtColumns, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨lt_length_of_isSome h.1.1.1, h⟩⟩

-- Membership in InDel (`inDelColumns`), with the three gaps written as `none`.
@[simp]
theorem mem_inDelColumns {X Y : List (Option α)} {k : ℕ} :
    k ∈ inDelColumns X Y ↔ IsGroupedCodonEnd X k ∧ Y.getD (k - 2) none = none ∧
      Y.getD (k - 1) none = none ∧ Y.getD k none = none := by
  simp only [inDelColumns, Finset.mem_filter, Finset.mem_range, Option.isNone_iff_eq_none]
  exact ⟨fun h => h.2, fun h => ⟨lt_length_of_isSome h.1.1.1, h⟩⟩

-- Membership in FSinit (`fsInitColumns`): a codon end of `X` in none of IM, FSext and InDel.
theorem mem_fsInitColumns_iff {X Y : List (Option α)} {k : ℕ} :
    k ∈ fsInitColumns X Y ↔ IsCodonEnd X k ∧ (¬IsGroupedCodonEnd X k ∨
      (¬(codonAt Y k).isSome ∧ ¬(Y.getD (k - 2) none = none ∧ Y.getD (k - 1) none = none ∧
        Y.getD k none = none))) := by
  simp only [fsInitColumns, Finset.mem_sdiff, Finset.mem_union, mem_codonEnds, mem_imColumns,
    mem_fsExtColumns, mem_inDelColumns]
  unfold IsGroupedCodonEnd
  tauto

-- Membership in MFS (`mfsColumns`).
@[simp]
theorem mem_mfsColumns {X Y : List (Option α)} {j : ℕ} :
    j ∈ mfsColumns X Y ↔ (X.getD j none).isSome ∧ (Y.getD j none).isSome ∧
      ∃ e ∈ fsInitColumns X Y, (letterRank X e + 2) / 3 = (letterRank X j + 2) / 3 := by
  simp only [mfsColumns, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨lt_length_of_isSome h.1, h⟩⟩

-- `frameshiftScore` written out in terms of the classes.
theorem frameshiftScore_def [DivisionRing K] (tr : α × α × α → β) (saa : β → β → K)
    (san : α → α → K) (gap fsOpen fsExtend : K) (aln : Alignment α) :
    frameshiftScore tr saa san gap fsOpen fsExtend aln =
      let A := aln.map Prod.fst
      let B := aln.map Prod.snd
      let c := fun (X Y : List (Option α)) (k : ℕ) =>
        (Option.map₂ (fun x y => saa (tr x) (tr y)) (codonAt X k) (codonAt Y k)).getD 0
      let D := fun (X Y : List (Option α)) =>
        ∑ k ∈ fsExtColumns X Y, (c X Y k / 2 + fsExtend) + ((inDelColumns X Y).card : K) * gap +
          ((X.reduceOption.length : K) / 3 - (imColumns X Y).card - (fsExtColumns X Y).card -
            (inDelColumns X Y).card) * fsOpen +
          ∑ k ∈ mfsColumns X Y, (Option.map₂ san (X.getD k none) (Y.getD k none)).getD 0 / 2
      ∑ k ∈ imColumns A B, c A B k + D A B + D B A := by
  simp only [frameshiftScore, directionalScore, codonPairScore]

/-! ### Basic properties -/

/-- **IM is symmetric (CDS alignment).** Let $X'$ and $Y'$ be gapped rows: finite lists of entries,
in columns numbered from $0$, each a letter of an alphabet $\alpha$ or a gap (an entry past the end
of a list reads as a gap). Say that column $k$ ends a grouped codon of a row $r$ when $k \ge 2$,
the entries $r[k-2]$, $r[k-1]$ and $r[k]$ are letters, and the number of letters among
$r[0], \dots, r[k]$ is a multiple of $3$, and let $\mathrm{IM}_{X \to Y}$ be the set of columns
that end a grouped codon of $X'$ and a grouped codon of $Y'$. Then
$\mathrm{IM}_{X \to Y} = \mathrm{IM}_{Y \to X}$.

Source: [S. Jammali, E. Kuitche, A. Rachati, F. Bélanger, M. Scott and A. Ouangraoua, *Aligning
coding sequences with frameshift extension penalties* (Preliminaries, before Definition
3)][jammali2017frameshift], where Jammali et al. state it for the two rows of an alignment with no
column of two gaps between two CDS; derived here for any two gapped rows. -/
theorem imColumns_comm (X Y : List (Option α)) : imColumns X Y = imColumns Y X := by
  ext k
  simp only [imColumns, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, hX, hY⟩
    exact ⟨lt_length_of_isSome hY.1.1, hY, hX⟩
  · rintro ⟨-, hY, hX⟩
    exact ⟨lt_length_of_isSome hX.1.1, hX, hY⟩

-- The number of codons of a row is the sum of the sizes of IM, FSext, InDel and FSinit.
theorem card_codonEnds_eq_add (X Y : List (Option α)) :
    (codonEnds X).card = (imColumns X Y).card + (fsExtColumns X Y).card +
      (inDelColumns X Y).card + (fsInitColumns X Y).card := by
  -- IM, FSext and InDel are filters of the same range as the codon ends, by stronger predicates.
  have hIM : imColumns X Y ⊆ codonEnds X := Finset.monotone_filter_right _ fun _ _ h => h.1.1
  have hFS : fsExtColumns X Y ⊆ codonEnds X := Finset.monotone_filter_right _ fun _ _ h => h.1.1
  have hID : inDelColumns X Y ⊆ codonEnds X := Finset.monotone_filter_right _ fun _ _ h => h.1.1
  have hIMFS : Disjoint (imColumns X Y) (fsExtColumns X Y) :=
    Finset.disjoint_filter.mpr fun _ _ a b => b.2.2 a.2.1
  -- A column of IM or FSext has a letter of `Y` in it; a column of InDel has a gap of `Y`.
  have hIMID : Disjoint (imColumns X Y) (inDelColumns X Y) :=
    Finset.disjoint_filter.mpr fun _ _ a b => by
      have h := (codonAt_isSome_iff.mp a.2.2).2.2.2
      rw [Option.isNone_iff_eq_none.mp b.2.2.2] at h
      exact absurd h (by simp)
  have hFSID : Disjoint (fsExtColumns X Y) (inDelColumns X Y) :=
    Finset.disjoint_filter.mpr fun _ _ a b => by
      have h := (codonAt_isSome_iff.mp a.2.1).2.2.2
      rw [Option.isNone_iff_eq_none.mp b.2.2.2] at h
      exact absurd h (by simp)
  have hsub : imColumns X Y ∪ fsExtColumns X Y ∪ inDelColumns X Y ⊆ codonEnds X :=
    Finset.union_subset (Finset.union_subset hIM hFS) hID
  have hdisj : Disjoint (imColumns X Y ∪ fsExtColumns X Y) (inDelColumns X Y) :=
    Finset.disjoint_union_left.mpr ⟨hIMID, hFSID⟩
  rw [fsInitColumns, Finset.card_sdiff_of_subset hsub, Finset.card_union_of_disjoint hdisj,
    Finset.card_union_of_disjoint hIMFS]
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_union_of_disjoint hIMFS] at this
  omega

theorem card_codonEnds (r : List (Option α)) :
    (codonEnds r).card = r.reduceOption.length / 3 := by
  induction r using List.reverseRecOn with
  | nil => simp [codonEnds]
  | append_singleton s x ih =>
    have hlt : ∀ k ∈ Finset.range s.length, IsCodonEnd (s ++ [x]) k ↔ IsCodonEnd s k := by
      intro k hk
      rw [Finset.mem_range] at hk
      simp only [IsCodonEnd, letterRank, List.getD_append _ _ _ _ hk,
        List.take_append_of_le_length (by omega : k + 1 ≤ s.length)]
    have hlast : IsCodonEnd (s ++ [x]) s.length ↔
        x.isSome ∧ 3 ∣ (s ++ [x]).reduceOption.length := by
      simp only [IsCodonEnd, letterRank, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
        List.getD_cons_zero]
      rw [List.take_of_length_le (by simp)]
    have hsplit : codonEnds (s ++ [x]) =
        (if IsCodonEnd (s ++ [x]) s.length then {s.length} else ∅) ∪ codonEnds s := by
      rw [codonEnds, List.length_append, List.length_singleton, Finset.range_add_one,
        Finset.filter_insert, Finset.filter_congr hlt]
      split_ifs
      · rw [Finset.insert_eq]
        rfl
      · rw [Finset.empty_union]
        rfl
    have hnot : s.length ∉ codonEnds s := by simp [codonEnds]
    rw [hsplit, List.reduceOption_append, List.length_append]
    rcases x with _ | a
    · simp [hlast, ih]
    · rw [Finset.card_union_of_disjoint (by split_ifs <;> simp [hnot]), ih]
      simp only [hlast, Option.isSome_some, true_and, List.reduceOption_append,
        List.length_append]
      simp only [List.reduceOption_singleton, Option.toList_some, List.length_singleton]
      rw [Nat.succ_div]
      by_cases h3 : 3 ∣ s.reduceOption.length + 1
      · simp [h3, Nat.add_comm]
      · simp [h3]

theorem fsOpen_coeff_eq_card_fsInitColumns [DivisionRing K] [CharZero K]
    (X Y : List (Option α)) (h : IsCDS X.reduceOption) :
    (X.reduceOption.length : K) / 3 - (imColumns X Y).card - (fsExtColumns X Y).card -
      (inDelColumns X Y).card = (fsInitColumns X Y).card := by
  have hcard := card_codonEnds_eq_add X Y
  rw [card_codonEnds] at hcard
  have hdiv : ((X.reduceOption.length / 3 : ℕ) : K) = (X.reduceOption.length : K) / 3 := by
    rw [Nat.cast_div_charZero h, Nat.cast_ofNat]
  rw [← hdiv, hcard]
  push_cast
  abel

theorem frameshiftScore_swap [DivisionRing K] (tr : α × α × α → β) (saa : β → β → K)
    (san : α → α → K) (gap fsOpen fsExtend : K) (hsaa : ∀ a b, saa a b = saa b a)
    (aln : Alignment α) :
    frameshiftScore tr saa san gap fsOpen fsExtend (aln.map Prod.swap) =
      frameshiftScore tr saa san gap fsOpen fsExtend aln := by
  have h1 : (aln.map Prod.swap).map Prod.fst = aln.map Prod.snd := by simp
  have h2 : (aln.map Prod.swap).map Prod.snd = aln.map Prod.fst := by simp
  have hc : ∀ k, codonPairScore tr saa (aln.map Prod.snd) (aln.map Prod.fst) k =
      codonPairScore tr saa (aln.map Prod.fst) (aln.map Prod.snd) k := fun k => by
    unfold codonPairScore
    rw [Option.map₂_comm (g := fun x y => saa (tr x) (tr y)) (fun x y => hsaa _ _)]
  rw [frameshiftScore, frameshiftScore, h1, h2, imColumns_comm]
  simp only [hc]
  exact add_right_comm _ _ _

end Cslib.Bioinformatics.Alignment.FrameshiftScore
