/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Indexing.PrefixFreeParse
import CSLibExt.Bioinformatics.Indexing.PrefixFreeParseScan

/-!
# Scanning a genomic text for its prefix-free parse

Use `Fin 4` for A, C, G, T, in that order. The generic prefix-free parse specifies its dictionary
by testing substrings and its ranks by searching for dictionary entries at every position. Here a
single right-to-left scan of the bases emits the phrase occurrences in text order. In particular,
the single start marker is not a window of `w` start markers. Ranks are assigned only after the
scan, using the distinct phrases it emitted; no running-time or workspace bound is asserted.

Source: Boucher, Gagie, Kuhnle, Langmead, Manzini and Mun, *Prefix-free parsing for building big
BWTs*, Algorithms for Molecular Biology 14 (2019), 13, “Theory of prefix free parsing”, Lemmas 1–5.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.PrefixFreeParse

open Cslib.Bioinformatics.Indexing.PrefixFreeParse
open Cslib.Bioinformatics.Indexing.PrefixFreeParse.Sym
open Cslib.Algorithms.Lean.SuffixArray

/-- Order the marked DNA alphabet as `# < ⊣ < A < C < G < T`, with bases encoded as `0,1,2,3`.
Boucher et al., “Theory of prefix free parsing”, require both sentinels below all letters;
the order between sentinels and this numbering of the bases are conventions chosen here. -/
scoped instance symbolOrder : LinearOrder (Sym (Fin 4)) := by
  let code : Sym (Fin 4) → ℕ
    | start => 0
    | stop => 1
    | letter a => a.val + 2
  refine LinearOrder.lift' code ?_
  intro x y h
  cases x <;> cases y <;> simp_all [code, Fin.val_inj]

/-- Scan a DNA sequence from its right end with terminal buffer `⊣^w`. After prepending a base,
emit the whole buffer if its first `w` symbols form a trigger and retain just those symbols;
otherwise retain the whole buffer. Prepend `#` to the final buffer and put it first in the list.
The trigger set on marked words is `E ∪ {#, ⊣^w}`. This scan realizes the phrase convention of
Boucher et al., “Theory of prefix free parsing”; the right-to-left construction is given here. -/
def phraseOccurrences (w : ℕ) (E : Set (List (Fin 4))) [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) : List (List (Sym (Fin 4))) :=
  let z := T.foldr (fun a (z : List (Sym (Fin 4)) × List (List (Sym (Fin 4)))) =>
    let d := letter a :: z.1
    let window := d.take w
    if window ∈ triggers w E then (window, d :: z.2) else (d, z.2))
    (List.replicate w stop, [])
  (start :: z.1) :: z.2

/-- From the scanned DNA phrases form their finite set and replace each occurrence in order by
its zero-based index in the lexicographically sorted set, retaining repetitions. Source: Boucher
et al., “Theory of prefix free parsing”, definitions of the dictionary and rank parse; using the
occurrence scan for both outputs is the implementation given here. -/
def dictionaryAndParse (w : ℕ) (E : Set (List (Fin 4))) [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) : Finset (List (Sym (Fin 4))) × List ℕ :=
  let ps := phraseOccurrences w E T
  let D := ps.toFinset
  (D, ps.map D.sort.idxOf)

/-- For any DNA text, positive width $w$, and decidable trigger set $E$ all of whose words have
length $w$, the scan yields exactly the substring-defined dictionary and the left-to-right list
of zero-based lexicographic phrase ranks. Source: Boucher et al., “Theory of prefix free parsing”,
definitions of $D$ and $P$; agreement of this particular scan with those definitions is proved here.
-/
theorem dictionaryAndParse_eq {w : ℕ} {E : Set (List (Fin 4))} [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) :
    dictionaryAndParse w E T = (dictionary w E T, parse w E T) :=
  scanDictionaryAndParse_eq hw hE

/-- Fix a DNA sequence $T$, a positive width $w$, and a decidable set of DNA triggers all of
length $w$. Form $S$ from the suffixes longer than $w$ of phrases in the scanned dictionary $D$.
Then $S$ is prefix-free, strict order between its members survives arbitrary continuations, and
every suffix of $\# T \dashv^w$ longer than $w$ has exactly one prefix in $S$, given by the prefix
map. Strict order of those prefixes implies strict order of their text suffixes. A permutation of
$0, \dots, |T|$ sorts the padded suffixes (the last index denotes the whole marked text) exactly
when it is the suffix array of $T \dashv$. Finally, dictionary occurrences at $i < j$ with no
dictionary occurrence strictly between them overlap in exactly $w$ symbols. Source: Boucher et al.,
“Theory of prefix free parsing”, Lemmas 1–5 and the phrase overlap convention; transfer to the
scanned DNA dictionary with $\# < \dashv < A < C < G < T$ is derived here. -/
theorem scannedSuffixes {w : ℕ} {E : Set (List (Fin 4))} [DecidablePred (· ∈ E)]
    (T : List (Fin 4)) (hw : 0 < w) (hE : ∀ e ∈ E, e.length = w) :
    let D := (dictionaryAndParse w E T).1
    let S := (D.biUnion fun d => d.tails.toFinset).filter fun s => w < s.length
    (∀ s ∈ S, ∀ t ∈ S, s <+: t → s = t) ∧
    (∀ s ∈ S, ∀ t ∈ S, s < t → ∀ u v, s ++ u < t ++ v) ∧
    (∀ x, x <:+ padded w T → w < x.length →
      ∀ s, s ∈ S ∧ s <+: x ↔ s = prefixMap w E T x) ∧
    (∀ x y, x <:+ padded w T → y <:+ padded w T → w < x.length → w < y.length →
      prefixMap w E T x < prefixMap w E T y → x < y) ∧
    (∀ σ : List ℕ, σ.Perm (List.range (T.length + 1)) →
      ((σ.map (paddedSuffix w T)).Pairwise (· < ·) ↔ σ = suffixArray (T.map letter ++ [stop]))) ∧
    (∀ i j, ∀ d ∈ D, ∀ e ∈ D, d <+: (padded w T).drop i → e <+: (padded w T).drop j → i < j →
      (∀ q, i < q → q < j → ∀ b ∈ D, ¬ b <+: (padded w T).drop q) → j + w = i + d.length) := by
  rw [dictionaryAndParse_eq T hw hE]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, _, _, hoverlap⟩ := prefixFreeParse_lemmas (T := T) hw hE
    (by decide) (by decide)
  exact ⟨h₁, h₂, h₃, h₄, h₅, hoverlap⟩

end Domains.Biology.ComputationalBiology.PrefixFreeParse
