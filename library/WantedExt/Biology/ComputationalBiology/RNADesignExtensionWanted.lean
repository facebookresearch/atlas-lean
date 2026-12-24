/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.DenseSATInNP
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Domains.Biology.ComputationalBiology.RNADesignExtension
public import Mathlib.Analysis.Real.Sqrt

/-!
# The complexity of RNA Design Extension in the Watson–Crick model

Bonnet, Rzążewski and Sikora prove that RNA Design Extension in the Watson–Crick model is
NP-complete (Theorem 3), and that it can be solved in time $\sqrt{3}^{\,n} n^{O(1)}$ and in time
$2^s n^{O(1)}$, with $n$ the number of positions of the structure and $s$ the number of positions
left unlabelled, both with polynomial space (Theorem 10). The problem, its instances and their
encoding as bitstrings are those of `Domains.Biology.ComputationalBiology.RNADesignExtension`.

NP-completeness is split into the two statements that the section on splitting an NP-completeness
proof of `WantedExt/README.md` describes: membership of `rnaDesignExtensionDec` in
`Cslib.Complexity.NP`, and a polynomial-time many-one reduction (`Cslib.Complexity.PolyManyOneRed`)
to `rnaDesignExtensionDec` from dense CNF-SAT (`Cslib.Complexity.DenseSAT.denseSatDec`). The source
reduces from E3-SAT restricted to formulas in which each variable occurs at most four times (proof
of Theorem 3); dense CNF-SAT is the starting problem here because it is proved NP-complete
(`Cslib.Complexity.CookLevin.Hardness.denseSatDec_npComplete`).

The two running times are two further statements, for CSLib's deterministic multi-tape Turing
machines over a binary alphabet with finitely many states
(`Turing.MultiTapeTM.DecidableInTimeAndSpace`), which bound the number of steps and the number of
visited work-tape cells on each input together; the repository's multi-tape time and space classes
are defined with the same predicate. The bounds are functions of the input bitstring `x`: the
exponential factors use the length `n` of the structure and the number `s` of unlabelled positions
of the instance that `x` decodes to (`structureLength`, `unlabelledCount`), and the polynomial
factors use the length of `x`.

## Main statements

* `rnaDesignExtensionDec_mem_NP`: membership in NP (Theorem 3).
* `denseSatDec_polyManyOneRed_rnaDesignExtensionDec`: the reduction from dense CNF-SAT
  (Theorem 3).
* `rnaDesignExtensionDec_decidableInTimeAndSpace_sqrt_three_pow`: the first exact algorithm
  (Theorem 10 (i)).
* `rnaDesignExtensionDec_decidableInTimeAndSpace_two_pow`: the second exact algorithm
  (Theorem 10 (ii)).

## References

* [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
  (Theorem 3 and Theorem 10)][bonnet2018designing]
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.RNADesignExtensionWanted

open Domains.Biology.ComputationalBiology.RNADesignExtension

/-- **RNA Design Extension belongs to NP.** RNA Design Extension in the Watson–Crick model is the
decision problem on bitstrings that accepts a bitstring exactly when it decodes, under the
repository's canonical bitstring encoding of pairs of lists of natural numbers, to a pair $(S, w)$
of a structure word $S$, with the codes $0$ for a dot, $1$ for an opening and $2$ for a closing
parenthesis, and a partial labelling $w$, with the codes $1$, $2$, $3$, $4$ for the bases A, C, G, U
and $0$ for an unlabelled position, such that some sequence of bases of the length of $w$, carrying
the base that $w$ prescribes at each labelled position, has a unique secondary structure with the
largest number of pairs and the dot-bracket word of that structure is $S$. A secondary structure of
a sequence is a set of pairs $(i, j)$ of its positions, numbered from $0$, with $i < j$, joining A
with U or C with G, no two pairs sharing a position or crossing, with no minimum loop length; the
dot-bracket word of a set of pairs has an opening parenthesis at the first and a closing one at the
second position of each pair and dots elsewhere. This decision problem belongs to NP: for some
polynomial $p$ with natural-number coefficients and some polynomial-time computable function $V$
from pairs of bitstrings to booleans, a bitstring $x$ is accepted exactly when $V(x, y)$ holds for
some bitstring $y$ of length at most $p(|x|)$, where $|x|$ is the length of $x$.

Source: [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
(Theorem 3 and the first paragraph of its proof)][bonnet2018designing]. -/
public theorem_wanted rnaDesignExtensionDec_mem_NP :
    rnaDesignExtensionDec ∈ Cslib.Complexity.NP

/-- **Dense CNF-SAT reduces to RNA Design Extension.** RNA Design Extension in the Watson–Crick
model is the decision problem on bitstrings that accepts a bitstring exactly when it decodes, under
the repository's canonical bitstring encoding of pairs of lists of natural numbers, to a pair
$(S, w)$ of a structure word $S$, with the codes $0$ for a dot, $1$ for an opening and $2$ for a
closing parenthesis, and a partial labelling $w$, with the codes $1$, $2$, $3$, $4$ for the bases A,
C, G, U and $0$ for an unlabelled position, such that some sequence of bases of the length of $w$,
carrying the base that $w$ prescribes at each labelled position, has a unique secondary structure
with the largest number of pairs and the dot-bracket word of that structure is $S$. A secondary
structure of a sequence is a set of pairs $(i, j)$ of its positions, numbered from $0$, with
$i < j$, joining A with U or C with G, no two pairs sharing a position or crossing, with no minimum
loop length; the dot-bracket word of a set of pairs has an opening parenthesis at the first and a
closing one at the second position of each pair and dots elsewhere. Dense CNF-SAT is the decision
problem on bitstrings that accepts a bitstring exactly when the formula in conjunctive normal form
obtained by decoding it in the dense clause encoding is satisfiable. There is a polynomial-time
many-one reduction from dense CNF-SAT to RNA Design Extension: a polynomial-time computable map $f$
on bitstrings such that, for every bitstring $x$, dense CNF-SAT accepts $x$ exactly when RNA Design
Extension accepts $f(x)$.

Source: [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
(Theorem 3 and its proof)][bonnet2018designing], which proves NP-hardness by a reduction from
E3-SAT, in which every clause has exactly three distinct literals, restricted to formulas in which
each variable occurs at most four times; the reduction here starts instead from dense CNF-SAT,
chosen because its NP-completeness, the Cook–Levin theorem for dense CNF-SAT, is proved in Lean. -/
public theorem_wanted denseSatDec_polyManyOneRed_rnaDesignExtensionDec :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.DenseSAT.denseSatDec rnaDesignExtensionDec

/-- **RNA Design Extension in time $\sqrt{3}^{\,n}$ times a polynomial, in polynomial space.** RNA
Design Extension in the Watson–Crick model is the decision problem on bitstrings that accepts a
bitstring exactly when it decodes, under the repository's canonical bitstring encoding of pairs of
lists of natural numbers, to a pair $(S, w)$ of a structure word $S$, with the codes $0$ for a dot,
$1$ for an opening and $2$ for a closing parenthesis, and a partial labelling $w$, with the codes
$1$, $2$, $3$, $4$ for the bases A, C, G, U and $0$ for an unlabelled position, such that some
sequence of bases of the length of $w$, carrying the base that $w$ prescribes at each labelled
position, has a unique secondary structure with the largest number of pairs and the dot-bracket word
of that structure is $S$. A secondary structure of a sequence is a set of pairs $(i, j)$ of its
positions, numbered from $0$, with $i < j$, joining A with U or C with G, no two pairs sharing a
position or crossing, with no minimum loop length; the dot-bracket word of a set of pairs has an
opening parenthesis at the first and a closing one at the second position of each pair and dots
elsewhere. For some natural number $c$, a deterministic multi-tape Turing machine over a binary
alphabet with finitely many states decides RNA Design Extension so that, on every bitstring $x$ of
length $\ell$, it halts within $\lceil \sqrt{3}^{\,n} \, c \, (\ell + 1)^c \rceil$ steps with output
true exactly when $x$ is accepted, and visits at most $c \, (\ell + 1)^c$ work-tape cells in total,
with $n$ the number of letters of the structure word of the pair that $x$ decodes to ($n = 0$ if $x$
decodes to no pair).

Source: [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
(Theorem 10 (i))][bonnet2018designing], where the running time is written $\sqrt{3}^{\,n} n^{O(1)}$,
with polynomial space. -/
public theorem_wanted rnaDesignExtensionDec_decidableInTimeAndSpace_sqrt_three_pow :
    ∃ c : ℕ, Turing.MultiTapeTM.DecidableInTimeAndSpace {x | rnaDesignExtensionDec x = true}
      (Function.Embedding.refl _)
      (fun x => ⌈Real.sqrt 3 ^ structureLength x * c * ((x.length : ℝ) + 1) ^ c⌉₊)
      (fun x => c * (x.length + 1) ^ c)

/-- **RNA Design Extension in time $2^s$ times a polynomial, in polynomial space.** RNA Design
Extension in the Watson–Crick model is the decision problem on bitstrings that accepts a bitstring
exactly when it decodes, under the repository's canonical bitstring encoding of pairs of lists of
natural numbers, to a pair $(S, w)$ of a structure word $S$, with the codes $0$ for a dot, $1$ for
an opening and $2$ for a closing parenthesis, and a partial labelling $w$, with the codes $1$, $2$,
$3$, $4$ for the bases A, C, G, U and $0$ for an unlabelled position, such that some sequence of
bases of the length of $w$, carrying the base that $w$ prescribes at each labelled position, has a
unique secondary structure with the largest number of pairs and the dot-bracket word of that
structure is $S$. A secondary structure of a sequence is a set of pairs $(i, j)$ of its positions,
numbered from $0$, with $i < j$, joining A with U or C with G, no two pairs sharing a position or
crossing, with no minimum loop length; the dot-bracket word of a set of pairs has an opening
parenthesis at the first and a closing one at the second position of each pair and dots elsewhere.
For some natural number $c$, a deterministic multi-tape Turing machine over a binary alphabet with
finitely many states decides RNA Design Extension so that, on every bitstring $x$ of length $\ell$,
it halts within $2^s \, c \, (\ell + 1)^c$ steps with output true exactly when $x$ is accepted, and
visits at most $c \, (\ell + 1)^c$ work-tape cells in total, with $s$ the number of entries $0$ of
the partial labelling of the pair that $x$ decodes to ($s = 0$ if $x$ decodes to no pair).

Source: [É. Bonnet, P. Rzążewski and F. Sikora, *Designing RNA Secondary Structures is Hard*
(Theorem 10 (ii))][bonnet2018designing], where the running time is written $2^s n^{O(1)}$, with
polynomial space and $n$ the length of the structure. -/
public theorem_wanted rnaDesignExtensionDec_decidableInTimeAndSpace_two_pow :
    ∃ c : ℕ, Turing.MultiTapeTM.DecidableInTimeAndSpace {x | rnaDesignExtensionDec x = true}
      (Function.Embedding.refl _)
      (fun x => 2 ^ unlabelledCount x * c * (x.length + 1) ^ c)
      (fun x => c * (x.length + 1) ^ c)

end WantedExt.Biology.ComputationalBiology.RNADesignExtensionWanted
