# The Post correspondence problem is undecidable for five pairs with a forced start and end

The Post correspondence problem stays undecidable for lists of five pairs of nonempty binary words in which every solution starts with the
first pair and ends with the last, and the last pair occurs in a primitive solution only at its end.

For a list $(v_1, w_1), \dots, (v_5, w_5)$ of pairs of words, a *solution* of the [Post correspondence problem](pcp.md) is a nonempty sequence
$i_1, \dots, i_\ell \in \{1, \dots, 5\}$ with

$$
v_{i_1} v_{i_2} \cdots v_{i_\ell} = w_{i_1} w_{i_2} \cdots w_{i_\ell} ,
$$

and a solution is *primitive* if it is not the concatenation of two shorter solutions. Consider the lists with the following three
properties:

1. all ten words $v_1, \dots, v_5, w_1, \dots, w_5$ are nonempty words over $\{0, 1\}$;
2. every solution has $i_1 = 1$ and $i_\ell = 5$;
3. every primitive solution has $i_j \ne 5$ for all $j < \ell$.

**Theorem (Neary; Rote).** No algorithm decides, for a list of five pairs with these three properties, whether it has a solution: no algorithm
halts on every such list and answers correctly whether it has one.

The first pair, in contrast, may occur inside a primitive solution. The lists in the proof come from Neary's reduction of the halting problem
for binary tag systems: $(1, 1\langle u_0\rangle \cdots \langle u_l\rangle 10)$, $(10^\beta 1, 110)$, $(10^\beta 1, 0)$, $(1, 0)$ and an end pair
$(10^\beta 1^n, 1^n)$, where $\beta$ is the deletion number of the tag system, $c \to u_0 \cdots u_l b$ its rule for the letter $c$, and
$\langle b\rangle = 10^\beta 1$, $\langle c\rangle = 1$ encode the letters. Neary takes $n = 4$; since a block of four $1$s can occur in the
encoding, Rote's correction takes $n$ larger than any block of $1$s that can occur there, which gives property 3. This strengthens the undecidability of
[the Post correspondence problem for five pairs of words](the-post-correspondence-problem-is-undecidable-f.md).

## Depends on

- [The Post correspondence problem](pcp.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for binary tag systems is undecidable](../../equivalence-of-models/tag-systems/the-halting-problem-for-binary-tag-systems-is-un.md)

## Expansion

The proof of Theorem 11 reduces only the restricted tag systems of Neary's Lemma 9, not the general halting problem for binary tag
systems: "Let $\mathcal{T}'_{\mathcal{C}}$ be an arbitrary binary tag system with deletion number $\beta$, alphabet $\{b, c\}$ and
rules of the form $b \to b$ and $c \to u_0 u_1 \dots u_l b$ ($u_i \in \{b, c\}$). The halting problem is undecidable for tag
systems of the form of $\mathcal{T}'_{\mathcal{C}}$ when given $u_{\beta-1} u_\beta \dots u_l b$ as input." The reduction also
uses two facts from the construction behind Lemma 9: with the length of $u$ chosen as in the proof of Theorem 11, the system halts
exactly when it reaches the one-letter dataword $b$; and, as Rote's footnote 3 puts it, "every block of length $|u| + 1$ must
contain a symbol $b$", which property 3 needs. A good expansion adds and links a page for Lemma 9 in this form, with these two
facts.

## Sources

- T. Neary, "Undecidability in binary tag systems and the Post correspondence problem for five pairs of words", in *32nd Symposium on
  Theoretical Aspects of Computer Science (STACS 2015)*, LIPIcs 30, pp. 649–661, 2015, doi:10.4230/LIPIcs.STACS.2015.649, read in the
  open-access copy <https://drops.dagstuhl.de/storage/00lipics/lipics-vol030-stacs2015/LIPIcs.STACS.2015.649/LIPIcs.STACS.2015.649.pdf>
  (the published version): Definition 10, Theorem 11 and its proof (the five pairs, the encodings $\langle b\rangle$ and $\langle c\rangle$,
  the leftmost pair and the end pair).
- G. Rote, "Probabilistic finite automaton emptiness is undecidable for a fixed automaton", in *50th International Symposium on Mathematical
  Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, paper 86, 2025, doi:10.4230/LIPIcs.MFCS.2025.86, read in the publisher copy at
  <https://drops.dagstuhl.de/storage/00lipics/lipics-vol345-mfcs2025/LIPIcs.MFCS.2025.86/LIPIcs.MFCS.2025.86.pdf>: Section 2.8 with its
  footnote 3 (the start and end pairs of Neary's instances, the primitive solutions, and the corrected end pair
  $(10^\beta 1^{\lvert u\rvert + 99}, 1^{\lvert u\rvert + 99})$) and Section 4 (the words of Neary's instances are nonempty), in the
  numbering of that version.
