/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.CombinatorialRNADesign
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# RNA Design Extension in the Watson–Crick model

Bonnet, Rzążewski and Sikora study how hard it is to find RNA sequences that fold into a
prescribed shape. Such a shape, a pseudoknot-free secondary structure, is written as a word over
opening and closing parentheses and dots whose parentheses are well nested, two matched
parentheses marking a pair of positions. In the Watson–Crick model a sequence over the bases A, C,
G, U folds into the secondary structures with the largest number of pairs, where only A pairs with
U and only C pairs with G. RNA Design Extension asks, for a structure and a labelling of some of
its positions by bases, whether the labelling extends to a sequence whose unique optimal structure
is the given one.

Secondary structures, the Watson–Crick model and designs are those of
`Domains.Biology.ComputationalBiology.CombinatorialRNADesign`. A secondary structure of a sequence
`s` is a finite set of pairs `(i, j)` of positions of `s`, numbered from `0`, with `i < j`, joining
bases that may pair, no two pairs sharing a position or crossing, and with no minimum loop length.
The Watson–Crick model allows the pairs `{A, U}` and `{C, G}` (`allowedPair false`). The sequence
`s` is a design for a set `R` of pairs when `R` is the unique secondary structure of `s` with the
largest number of pairs (`IsDesignFor`), the notion of design of the source (§2, Designs), under
which every other structure of `s` has strictly more unpaired positions.

Instances are raw data, as in the repository's other decision problems. The structure is a word
of codes, `0` for a dot, `1` for an opening and `2` for a closing parenthesis. The dot-bracket word
of a set `R` of pairs on `n` positions (`dotBracket n R`) has an opening parenthesis at the first
and a closing one at the second position of each pair, and dots elsewhere. The partial labelling
is a list of codes, `0` for an unlabelled position and `1`, `2`, `3`, `4` for A, C, G, U
(`baseCode`): the coding of the source, which writes `?` for an unlabelled position. An instance
`(S, w)` is a yes-instance (`ExtendsToDesign`) when `S` is the dot-bracket word, on as many
positions as `w` has, of a set `R` of pairs that has a design extending `w` (`IsExtension`); such
an `R` is a secondary structure of the design. A structure word with a code above `2` or with a
length other than that of the labelling, a word that is the dot-bracket word of no secondary
structure, and a labelling with a code above `4` give no-instances. The empty instance, an empty
structure word with an empty labelling, is a yes-instance: the empty sequence is a design for the
empty set of pairs.

`rnaDesignExtensionDec` is the decision problem over bitstrings, with the repository's canonical
bitstring encoding of pairs of lists of natural numbers. `structureLength` and `unlabelledCount`
read off an encoded instance the length `n` of its structure and the number `s` of its unlabelled
positions, on which the running times of the source's exact algorithms depend. The complexity
results are stated in `WantedExt.Biology.ComputationalBiology.RNADesignExtensionWanted`.

## Main definitions

* `baseCode`, `IsExtension`: the codes of the bases, and the sequences extending a partial
  labelling.
* `dotBracket`: the dot-bracket word of a set of pairs.
* `ExtendsToDesign`: the yes-instances of RNA Design Extension in the Watson–Crick model.
* `rnaDesignExtensionDec`: RNA Design Extension as a decision problem over bitstrings.
* `structureLength`, `unlabelledCount`: the length of the structure and the number of unlabelled
  positions of an encoded instance.

## References

* [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
  (§1 and §2)][bonnet2018designing]
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.RNADesignExtension

open Domains.Biology.ComputationalBiology.CombinatorialRNADesign
open Domains.Biology.Omics.MiRNADuplexScore (Base)
open MetaMathlibExt.BitstringEncoding (bitDecode)

/-- **Code of a base.** The code of a base in a partial labelling: $1$ for A, $2$ for C, $3$ for
G and $4$ for U.

Source: [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
(§2, Sequences and extensions)][bonnet2018designing]. -/
def baseCode : Base → ℕ
  | .A => 1
  | .C => 2
  | .G => 3
  | .U => 4

/-- **Extension of a partial labelling.** A partial labelling of $n$ positions is a list $w$ of
$n$ natural numbers, its entry $w_k$ at position $k$ (counting from $0$) leaving the position
unlabelled when $w_k = 0$ and prescribing the base A, C, G or U when $w_k$ is $1$, $2$, $3$ or $4$.
A sequence $s$ of bases is an extension of $w$ when $s$ and $w$ have the same length and, at every
position $k$, either $w_k = 0$ or $w_k$ is the code of the base $s_k$: $1$ for A, $2$ for C, $3$
for G and $4$ for U.

Source: [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
(§2, Sequences and extensions)][bonnet2018designing], which writes $?$ for an unlabelled position.
-/
def IsExtension (s : List Base) (w : List ℕ) : Prop :=
  List.Forall₂ (fun b c => c = 0 ∨ c = baseCode b) s w

/-- **Dot-bracket word of a set of pairs.** For a natural number $n$ and a finite set $R$ of pairs
of natural numbers, the word of length $n$ whose letter at position $k$, for
$k = 0, 1, \ldots, n - 1$, is $1$ (an opening parenthesis) if $k$ is the first entry of some pair
of $R$, is $2$ (a closing parenthesis) if $k$ is the second entry of some pair of $R$ and the first
entry of none, and is $0$ (a dot) otherwise.

Source: introduced here, for the secondary structures of [É. Bonnet, P. Rzążewski and F. Sikora,
*Designing RNA Secondary Structures is Hard* (§2, Secondary structures and
Designs)][bonnet2018designing], which are written there as words over opening and closing
parentheses and dots whose parentheses are well nested, two matched parentheses marking a pair. -/
def dotBracket (n : ℕ) (R : Finset (ℕ × ℕ)) : List ℕ :=
  (List.range n).map fun k =>
    if ∃ p ∈ R, p.1 = k then 1 else if ∃ p ∈ R, p.2 = k then 2 else 0

/-- **RNA Design Extension in the Watson–Crick model.** For lists $S$ and $w$ of natural numbers,
the instance $(S, w)$ is a yes-instance when there are a finite set $R$ of pairs of natural numbers
and a sequence $s$ over the bases A, C, G, U such that three conditions hold. First, $S$ is the
dot-bracket word of $R$ on $n$ positions, where $n$ is the length of $w$: the word of length $n$
with letter $1$ (an opening parenthesis) at the first entry of each pair of $R$, letter $2$ (a
closing parenthesis) at the second entry of each pair of $R$ that is the first entry of none, and
letter $0$ (a dot) elsewhere. Second, $s$ is an extension of the partial labelling $w$: it has the
length of $w$ and, at each position where the entry of $w$ is not $0$, it carries the base this
entry codes, $1$, $2$, $3$ and $4$ coding A, C, G and U. Third, $s$ is a design for $R$ in the
Watson–Crick model: $R$ is the unique secondary structure of $s$ with the largest number of pairs,
where a secondary structure of $s$ is a finite set of pairs $(i, j)$ of positions of $s$, numbered
from $0$, with $i < j$, whose bases are A and U or C and G in either order, no two pairs sharing a
position and no two crossing (no pairs $(i, j)$ and $(k, l)$ with $i < k < j < l$).

Source: [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
(§1, the Watson–Crick model; §2, Designs)][bonnet2018designing], where the structure is a word over
parentheses and dots and the partial labelling a word over the bases and $?$, of the same length.
-/
def ExtendsToDesign (S w : List ℕ) : Prop :=
  ∃ (R : Finset (ℕ × ℕ)) (s : List Base),
    dotBracket w.length R = S ∧ IsExtension s w ∧ IsDesignFor (allowedPair false) s R

open Classical in
/-- **RNA Design Extension as a decision problem.** The decision problem on bitstrings that
decodes its input, with the repository's canonical bitstring encoding of pairs of lists of natural
numbers, to a pair $(S, w)$ and answers true exactly when $(S, w)$ is a yes-instance of RNA Design
Extension in the Watson–Crick model: the partial labelling $w$ (codes $0$ for an unlabelled
position and $1$, $2$, $3$, $4$ for A, C, G, U) extends to a design, in the Watson–Crick model, for
a secondary structure whose dot-bracket word is $S$ (codes $0$ for a dot, $1$ for an opening and
$2$ for a closing parenthesis). It answers false on bitstrings that decode to no pair.

Source: introduced here, encoding the problem RNA Design Extension of [É. Bonnet, P. Rzążewski and
F. Sikora, *Designing RNA Secondary Structures is Hard* (§2, Designs)][bonnet2018designing]. -/
noncomputable def rnaDesignExtensionDec : MetaMathlibExt.ComplexityTheory.DecisionProblem :=
  fun x =>
    match bitDecode (α := List ℕ × List ℕ) x with
    | some i => decide (ExtendsToDesign i.1 i.2)
    | none => false

/-- **Structure length of an encoded instance.** For a bitstring $x$, the length of the list $S$
when $x$ decodes, with the repository's canonical bitstring encoding of pairs of lists of natural
numbers, to a pair $(S, w)$, and $0$ when $x$ decodes to no pair.

Source: introduced here, for the length $n$ of the input structure in the running time of the
first exact algorithm of [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary
Structures is Hard* (Theorem 10)][bonnet2018designing]. -/
def structureLength (x : List Bool) : ℕ :=
  match bitDecode (α := List ℕ × List ℕ) x with
  | some i => i.1.length
  | none => 0

/-- **Unlabelled positions of an encoded instance.** For a bitstring $x$, the number of entries
equal to $0$ of the list $w$ when $x$ decodes, with the repository's canonical bitstring encoding
of pairs of lists of natural numbers, to a pair $(S, w)$, and $0$ when $x$ decodes to no pair.

Source: introduced here, for the number $s$ of unlabelled positions in the running time of the
second exact algorithm of [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary
Structures is Hard* (Theorem 10)][bonnet2018designing]. -/
def unlabelledCount (x : List Bool) : ℕ :=
  match bitDecode (α := List ℕ × List ℕ) x with
  | some i => i.2.count 0
  | none => 0

end Domains.Biology.ComputationalBiology.RNADesignExtension
